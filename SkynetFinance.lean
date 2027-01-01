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

/-!
  ## 金融決済の中核モデル
  送金・証券の受渡し・為替・暗号資産交換を「複数の振替を一括実行する取引」で表す
-/
namespace SkyNetFinance
open SkyNetAI

abbrev Asset := Nat    -- 0 = 円, 1 = 株式 など
abbrev Books := Asset → List Nat   -- 資産ごとの口座残高

def total : List Nat → Nat
  | [] => 0
  | b :: bs => b + total bs

/-- 出金。残高不足や口座なしは失敗 -/
def debit : List Nat → Nat → Nat → Option (List Nat)
  | [], _, _ => none
  | b :: bs, 0, x => if x ≤ b then some ((b - x) :: bs) else none
  | b :: bs, i + 1, x => (debit bs i x).map (b :: ·)

def credit : List Nat → Nat → Nat → Option (List Nat)
  | [], _, _ => none
  | b :: bs, 0, x => some ((b + x) :: bs)
  | b :: bs, i + 1, x => (credit bs i x).map (b :: ·)

def transfer (l : List Nat) (src dst x : Nat) : Option (List Nat) :=
  match debit l src x with
  | none => none
  | some m => credit m dst x

theorem debit_total : ∀ l i x l', debit l i x = some l' → total l' + x = total l
  | [], _, _, _, h => by simp [debit] at h
  | b :: bs, 0, x, l', h => by
    simp only [debit] at h
    split at h
    · cases h
      simp only [total]
      omega
    · contradiction
  | b :: bs, i + 1, x, l', h => by
    simp only [debit] at h
    cases hr : debit bs i x with
    | none => rw [hr] at h; simp at h
    | some r =>
      rw [hr] at h
      simp at h
      subst h
      have := debit_total bs i x r hr
      simp only [total]
      omega

theorem credit_total : ∀ l i x l', credit l i x = some l' → total l' = total l + x
  | [], _, _, _, h => by simp [credit] at h
  | b :: bs, 0, x, l', h => by
    simp only [credit] at h
    cases h
    simp only [total]
    omega
  | b :: bs, i + 1, x, l', h => by
    simp only [credit] at h
    cases hr : credit bs i x with
    | none => rw [hr] at h; simp at h
    | some r =>
      rw [hr] at h
      simp at h
      subst h
      have := credit_total bs i x r hr
      simp only [total]
      omega

theorem transfer_total (l : List Nat) (src dst x : Nat) (l' : List Nat)
    (h : transfer l src dst x = some l') : total l' = total l := by
  cases hs : debit l src x with
  | none => simp [transfer, hs] at h
  | some m =>
    simp only [transfer, hs] at h
    have := debit_total _ _ _ _ hs
    have := credit_total _ _ _ _ h
    omega

structure Leg where
  asset : Asset
  src : Nat
  dst : Nat
  amt : Nat

structure Tx where
  id : Nat
  legs : List Leg

def applyLegs : Books → List Leg → Option Books
  | f, [] => some f
  | f, g :: gs =>
    match transfer (f g.asset) g.src g.dst g.amt with
    | none => none
    | some l => applyLegs (fun a => if a = g.asset then l else f a) gs

theorem legs_total (ls : List Leg) : ∀ f f', applyLegs f ls = some f' →
    ∀ a, total (f' a) = total (f a) := by
  induction ls with
  | nil =>
    intro f f' h a
    simp [applyLegs] at h
    subst h
    rfl
  | cons g gs ih =>
    intro f f' h a
    simp only [applyLegs] at h
    split at h
    · contradiction
    · rename_i l hl
      rw [ih _ _ h a]
      by_cases e : a = g.asset
      · subst e
        simp [transfer_total _ _ _ _ _ hl]
      · simp [e]

structure Bank where
  books : Books
  done : List Nat := []   -- 処理済み取引ID

/-- 全部成功するか、何も変えないか -/
def settle (b : Bank) (tx : Tx) : Option Bank :=
  if b.done.contains tx.id then none
  else
    match applyLegs b.books tx.legs with
    | none => none
    | some f => some { books := f, done := tx.id :: b.done }

/-- 資産の総量は決済で増減しない -/
theorem settle_conserves (b : Bank) (tx : Tx) (b' : Bank)
    (h : settle b tx = some b') : ∀ a, total (b'.books a) = total (b.books a) := by
  unfold settle at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i f hf
      cases h
      exact legs_total _ _ _ hf

/-- 同じ取引は二重に決済されない -/
theorem no_double_settle (b : Bank) (tx : Tx) (b' : Bank)
    (h : settle b tx = some b') : settle b' tx = none := by
  unfold settle at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      simp [settle]

/-! ## 不正検知と衛星経由の決済 -/

structure World where
  bank : Bank
  mem : Memory := []                    -- 経路AIの学習
  history : List (Asset × Nat) := []    -- 不正検知の学習

/-- 同じ資産の過去平均の10倍を超える取引は保留(観測3件以上) -/
def suspicious (h : List (Asset × Nat)) (tx : Tx) : Bool :=
  tx.legs.any fun g =>
    let xs := (h.filter fun p => p.1 == g.asset).map Prod.snd
    decide (3 ≤ xs.length) && decide (10 * total xs < g.amt * xs.length)

inductive Result where
  | settled | held | noRoute | lost | rejected
  deriving Repr

def process (net : Network) (bad : List Link) (src dst : NodeId)
    (s : World) (tx : Tx) : World × Result :=
  if suspicious s.history tx then (s, .held)
  else
    match route net s.mem src dst with
    | none => (s, .noRoute)
    | some p =>
      match send bad s.mem p with
      | (m, false) => ({ s with mem := m }, .lost)
      | (m, true) =>
        match settle s.bank tx with
        | none => ({ s with mem := m }, .rejected)
        | some b =>
          ({ bank := b, mem := m,
             history := tx.legs.map (fun g => (g.asset, g.amt)) ++ s.history },
           .settled)

/-- 通信失敗・保留・拒否を含め、どの場合も総量は変わらない -/
theorem process_conserves (net : Network) (bad : List Link) (src dst : NodeId)
    (s : World) (tx : Tx) :
    ∀ a, total ((process net bad src dst s tx).1.bank.books a)
       = total (s.bank.books a) := by
  intro a
  unfold process
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i b hb
          exact settle_conserves _ _ _ hb a

def run (net : Network) (bad : List Link) :
    World → List Tx → World × List Result
  | s, [] => (s, [])
  | s, t :: ts =>
    let (s1, r) := process net bad 0 4 s t
    let (s2, rs) := run net bad s1 ts
    (s2, r :: rs)

/- デモ: 口座0が買い手、口座1が売り手 -/
def start : World :=
  { bank := { books := fun a =>
      if a = 0 then [1000, 500] else if a = 1 then [0, 10] else [] }
    history := [(0, 100), (0, 100), (0, 100)] }

def buy : Tx := ⟨1, [⟨0, 0, 1, 300⟩, ⟨1, 1, 0, 3⟩]⟩   -- 代金と株の同時受渡し
def tooMuch : Tx := ⟨2, [⟨0, 0, 1, 900⟩]⟩              -- 残高不足
def strange : Tx := ⟨3, [⟨0, 0, 1, 5000⟩]⟩             -- 異常な高額

def result := run demo [(1, 2)] start [buy, buy, buy, tooMuch, strange]

-- 期待値: lost, settled, rejected, rejected, held
#eval result.2
-- 期待値: ([700, 800], [3, 7])
#eval (result.1.bank.books 0, result.1.bank.books 1)

end SkyNetFinance
