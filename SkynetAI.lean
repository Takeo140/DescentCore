/-
  SkyNet AI 版(Lean 4、Mathlib 不要)
  ・衛星中継網のシミュレーション
  ・AI は通信の成否からリンク品質を学習し、経路を選ぶ
  ・学習内容がどうであっても、選んだ経路は安全条件を満たす(証明つき)
-/
namespace SkyNetAI

abbrev NodeId := Nat
abbrev Link := NodeId × NodeId

/-! ## 通信網 -/

structure Network where
  links : List Link           -- 双方向の無線リンク
  down  : List NodeId := []   -- 故障が判明しているノード

def connected (net : Network) (a b : NodeId) : Bool :=
  (net.links.contains (a, b) || net.links.contains (b, a))
    && !net.down.contains a && !net.down.contains b

def valid (net : Network) : List NodeId → Bool
  | []          => true
  | [a]         => !net.down.contains a
  | a :: b :: r => connected net a b && valid net (b :: r)

def neighbors (net : Network) (x : NodeId) : List NodeId :=
  (net.links.filterMap fun (a, b) =>
    if a == x then some b else if b == x then some a else none).filter
      (connected net x)

/-- 同じノードを二度通らない経路を列挙する(小規模網向け) -/
def paths (net : Network) (dst : NodeId) :
    Nat → NodeId → List NodeId → List (List NodeId)
  | 0, _, _ => []
  | f + 1, x, seen =>
    if x == dst then [[x]]
    else
      ((neighbors net x).filter fun n => !seen.contains n).flatMap fun n =>
        (paths net dst f n (n :: seen)).map (x :: ·)

/-! ## AI: オンライン学習 -/

structure Obs where
  link : Link
  ok   : Bool

abbrev Memory := List Obs

def key (a b : NodeId) : Link := if a ≤ b then (a, b) else (b, a)

def count (m : Memory) (k : Link) (ok : Bool) : Nat :=
  (m.filter fun o => o.link == k && o.ok == ok).length

/-- 推定品質(0〜1000)。観測が少ないリンクには探索ボーナスを加える -/
def quality (m : Memory) (a b : NodeId) : Nat :=
  let s := count m (key a b) true
  let f := count m (key a b) false
  min 1000 ((s + 1) * 1000 / (s + f + 2) + 100 / (s + f + 1))

/-- 経路の評価値: 各リンク品質の積 -/
def score (m : Memory) : List NodeId → Nat
  | a :: b :: r => quality m a b * score m (b :: r) / 1000
  | _           => 1000

def pick (s : List NodeId → Nat) :
    List (List NodeId) → Option (List NodeId)
  | [] => none
  | p :: ps =>
    match pick s ps with
    | none => some p
    | some q => some (if s q > s p then q else p)

def ok (net : Network) (src dst : NodeId) (p : List NodeId) : Bool :=
  valid net p && p.head? == some src && p.getLast? == some dst

def route (net : Network) (m : Memory) (src dst : NodeId) :
    Option (List NodeId) :=
  pick (score m)
    ((paths net dst (2 * net.links.length + 2) src [src]).filter
      (ok net src dst))

/-! ## 安全性の証明 -/

theorem pick_mem (s : List NodeId → Nat) :
    ∀ l p, pick s l = some p → p ∈ l
  | [], _, h => by simp [pick] at h
  | a :: l, p, h => by
    unfold pick at h
    split at h
    · cases h
      exact List.Mem.head _
    · rename_i q hq
      cases h
      split
      · exact List.Mem.tail _ (pick_mem s l q hq)
      · exact List.Mem.head _

/-- AI がどんな学習をしても、返る経路は有効で両端が正しい -/
theorem route_sound (net : Network) (m : Memory) (src dst : NodeId)
    (p : List NodeId) (h : route net m src dst = some p) :
    valid net p = true ∧ p.head? = some src ∧ p.getLast? = some dst := by
  have hp := (List.mem_filter.mp (pick_mem _ _ _ h)).2
  simpa [ok, Bool.and_eq_true, and_assoc] using hp

theorem valid_alive (net : Network) :
    ∀ p, valid net p = true → ∀ n ∈ p, net.down.contains n = false
  | [], _, _, hn => by cases hn
  | [a], h, n, hn => by
    have e : n = a := List.mem_singleton.mp hn
    subst e
    simpa only [valid, Bool.not_eq_true'] using h
  | a :: b :: r, h, n, hn => by
    simp only [valid, connected, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hn with e | hn'
    · subst e
      exact h.1.1.2
    · exact valid_alive net (b :: r) h.2 n hn'

theorem route_avoids_down (net : Network) (m : Memory) (src dst : NodeId)
    (p : List NodeId) (h : route net m src dst = some p) :
    ∀ n ∈ p, net.down.contains n = false :=
  valid_alive net p (route_sound net m src dst p h).1

/-! ## シミュレーション -/

/-- 1ホップずつ送る。bad は AI が事前には知らない不通リンク -/
def send (bad : List Link) : Memory → List NodeId → Memory × Bool
  | m, a :: b :: r =>
    let k := key a b
    if bad.contains k then (⟨k, false⟩ :: m, false)
    else send bad (⟨k, true⟩ :: m) (b :: r)
  | m, _ => (m, true)

/-- rounds 回通信し、各回の経路と到達可否を返す -/
def simulate (net : Network) (bad : List Link) (src dst : NodeId) :
    Nat → Memory → List (Option (List NodeId) × Bool)
  | 0, _ => []
  | n + 1, m =>
    match route net m src dst with
    | none => (none, false) :: simulate net bad src dst n m
    | some p =>
      let (m', delivered) := send bad m p
      (some p, delivered) :: simulate net bad src dst n m'

/- 0 = 金沢の地上局, 1,2,3 = 衛星, 4 = 遠隔地の地上局 -/
def demo : Network :=
  { links := [(0, 1), (1, 2), (2, 4), (0, 3), (3, 2)] }

-- 衛星1-2間が不通。期待値: 1回目は失敗し、2回目から衛星3経由で成功
#eval simulate demo [(1, 2)] 0 4 4 []

-- 衛星1の故障が判明している。期待値: 最初から衛星3経由
#eval simulate { demo with down := [1] } [] 0 4 2 []

-- 衛星2が故障。期待値: 経路なし
#eval simulate { demo with down := [2] } [] 0 4 2 []

end SkyNetAI
