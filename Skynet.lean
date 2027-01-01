/-
  SkyNet: 衛星中継通信網の経路制御モデル(Lean 4、Mathlib 不要)
  ・ノード = 地上局または衛星
  ・故障ノードを避けて経路を探す
  ・返した経路が正しいことを証明する
-/
namespace SkyNet

abbrev NodeId := Nat

structure Network where
  links : List (NodeId × NodeId)   -- 双方向の無線リンク
  down  : List NodeId := []        -- 故障中のノード

def connected (net : Network) (a b : NodeId) : Bool :=
  (net.links.contains (a, b) || net.links.contains (b, a))
    && !net.down.contains a && !net.down.contains b

/-- 経路上の全ノードが稼働し、隣どうしがリンクでつながっているか -/
def valid (net : Network) : List NodeId → Bool
  | []          => true
  | [a]         => !net.down.contains a
  | a :: b :: r => connected net a b && valid net (b :: r)

def neighbors (net : Network) (x : NodeId) : List NodeId :=
  (net.links.filterMap fun (a, b) =>
    if a == x then some b else if b == x then some a else none).filter
      (connected net x)

/-- 幅優先探索。待ち行列の経路は逆順で持つ -/
def bfs (net : Network) (dst : NodeId) :
    Nat → List (List NodeId) → List NodeId → Option (List NodeId)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, [] :: q, seen => bfs net dst f q seen
  | f + 1, (x :: p) :: q, seen =>
    if x == dst then some (x :: p).reverse
    else
      let next := (neighbors net x).filter fun n => !seen.contains n
      bfs net dst f (q ++ next.map (· :: x :: p)) (seen ++ next)

/-- 探索結果を検査してから返す -/
def route (net : Network) (src dst : NodeId) : Option (List NodeId) :=
  match bfs net dst (2 * net.links.length + 2) [[src]] [src] with
  | some p =>
    if valid net p && p.head? == some src && p.getLast? == some dst
    then some p else none
  | none => none

/-- 健全性: 返る経路は有効で、始点と終点が正しい -/
theorem route_sound (net : Network) (src dst : NodeId) (p : List NodeId)
    (h : route net src dst = some p) :
    valid net p = true ∧ p.head? = some src ∧ p.getLast? = some dst := by
  unfold route at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simpa [Bool.and_eq_true, and_assoc] using hc
    · contradiction
  · contradiction

/-- 有効な経路は故障ノードを通らない -/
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

theorem route_avoids_down (net : Network) (src dst : NodeId) (p : List NodeId)
    (h : route net src dst = some p) :
    ∀ n ∈ p, net.down.contains n = false :=
  valid_alive net p (route_sound net src dst p h).1

/- デモ: 0 = 金沢の地上局, 1,2,3 = 衛星, 4 = 遠隔地の地上局
   地上局どうしは直接つながず、必ず衛星を経由する -/
def demo : Network :=
  { links := [(0, 1), (1, 2), (2, 4), (0, 3), (3, 2)] }

#eval route demo 0 4                              -- 期待値: some [0, 1, 2, 4]
#eval route { demo with down := [1] } 0 4         -- 期待値: some [0, 3, 2, 4]
#eval route { demo with down := [2] } 0 4         -- 期待値: none

end SkyNet
