-- License Apache-2.0  Takeo Yamamoto
-- 021. 左畳み込み（foldl）
def k021_foldl {α β : Type} (f : β → α → β) : β → List α → β
  | acc, [] => acc
  | acc, x :: xs => k021_foldl f (f acc x) xs

-- 022. 右畳み込み（foldr）
def k022_foldr {α β : Type} (f : α → β → β) (init : β) : List α → β
  | [] => init
  | x :: xs => f x (k022_foldr f init xs)

-- 023. 写像変換（map）
def k023_map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: k023_map f xs

-- 024. 条件抽出（filter）
def k024_filter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: k024_filter p xs else k024_filter p xs

-- 025. 要素ペア化（zip）
def k025_zip {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x, y) :: k025_zip xs ys

-- 026. 末尾再帰反転（reverse）
def k026_reverse {α : Type} (xs : List α) : List α :=
  let rec go : List α → List α → List α
    | [], acc => acc
    | y :: ys, acc => go ys (y :: acc)
  go xs []

-- 027. ソート済みリストのマージ（merge）
def k027_merge (xs ys : List Nat) : List Nat :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | x :: xt, y :: yt =>
    if x ≤ y then x :: k027_merge xt (y :: yt)
    else y :: k027_merge (x :: xt) yt

-- 028. マージソート（mergeSort）
def k028_mergeSort (xs : List Nat) : List Nat :=
  let rec go (fuel : Nat) (ys : List Nat) : List Nat :=
    match fuel with
    | 0 => ys
    | f + 1 =>
      if ys.length ≤ 1 then ys
      else
        let mid := ys.length / 2
        let left := ys.take mid
        let right := ys.drop mid
        k027_merge (go f left) (go f right)
  go xs.length xs

-- 029. ランレングス圧縮（RLE）
def k029_rle {α : Type} [BEq α] : List α → List (α × Nat)
  | [] => []
  | x :: xs =>
    let rec go (cur : α) (cnt : Nat) : List α → List (α × Nat)
      | [] => [(cur, cnt)]
      | y :: ys =>
        if cur == y then go cur (cnt + 1) ys
        else (cur, cnt) :: go y 1 ys
    go x 1 xs

-- 030. スライディングウィンドウ分割
def k030_windows {α : Type} (w : Nat) (xs : List α) : List (List α) :=
  if w = 0 then []
  else
    let rec go : List α → List (List α)
      | [] => []
      | ys@(_ :: tail) =>
        let seg := ys.take w
        if seg.length = w then seg :: go tail else []
    go xs

-- 二分木定義（031〜035共通）
inductive BTree (α : Type) where
  | leaf : BTree α
  | node : BTree α → α → BTree α → BTree α

-- 031. 二分探索木（BST）への挿入
def k031_bstInsert (x : Nat) : BTree Nat → BTree Nat
  | .leaf => .node .leaf x .leaf
  | .node l v r =>
    if x < v then .node (k031_bstInsert x l) v r
    else if x > v then .node l v (k031_bstInsert x r)
    else .node l v r

-- 032. 二分探索木（BST）の探索
def k032_bstSearch (x : Nat) : BTree Nat → Bool
  | .leaf => false
  | .node l v r =>
    if x == v then true
    else if x < v then k032_bstSearch x l
    else k032_bstSearch x r

-- 033. 二分木の高さ計算
def k033_treeHeight {α : Type} : BTree α → Nat
  | .leaf => 0
  | .node l _ r => 1 + max (k033_treeHeight l) (k033_treeHeight r)

-- 034. 二分木の通りがけ順走査（Inorder Traversal）
def k034_inorder {α : Type} : BTree α → List α
  | .leaf => []
  | .node l v r => k034_inorder l ++ [v] ++ k034_inorder r

-- 035. 二分木のレベル順走査（BFS）
def k035_levelOrder {α : Type} (root : BTree α) : List α :=
  let rec go (queue : List (BTree α)) (fuel : Nat) : List α :=
    match fuel, queue with
    | 0, _ => []
    | _, [] => []
    | f + 1, .leaf :: rest => go rest f
    | f + 1, .node l v r :: rest => v :: go (rest ++ [l, r]) f
  let maxNodes := 2 ^ (k033_treeHeight root + 1)
  go [root] maxNodes

-- 隣接リストグラフ表現（頂点ID: Nat）
abbrev AdjGraph := List (Nat × List Nat)

def neighborsOf (g : AdjGraph) (u : Nat) : List Nat :=
  match g.find? (fun p => p.fst == u) with
  | some (_, ns) => ns
  | none => []

-- 036. グラフの幅優先探索（BFS 到達順リスト）
def k036_graphBFS (g : AdjGraph) (start : Nat) : List Nat :=
  let rec go (queue visited : List Nat) (fuel : Nat) : List Nat :=
    match fuel, queue with
    | 0, _ => visited.reverse
    | _, [] => visited.reverse
    | f + 1, u :: qs =>
      if visited.contains u then go qs visited f
      else
        let nexts := (neighborsOf g u).filter (fun v => !visited.contains v)
        go (qs ++ nexts) (u :: visited) f
  go [start] [] (g.length * g.length + 1)

-- 037. グラフの深さ優先探索（DFS 到達順リスト）
def k037_graphDFS (g : AdjGraph) (start : Nat) : List Nat :=
  let rec go (stack visited : List Nat) (fuel : Nat) : List Nat :=
    match fuel, stack with
    | 0, _ => visited.reverse
    | _, [] => visited.reverse
    | f + 1, u :: st =>
      if visited.contains u then go st visited f
      else
        let nexts := (neighborsOf g u).filter (fun v => !visited.contains v)
        go (nexts ++ st) (u :: visited) f
  go [start] [] (g.length * g.length + 1)

-- 038. 2頂点間の到達可能性判定
def k038_isReachable (g : AdjGraph) (src dst : Nat) : Bool :=
  (k036_graphBFS g src).contains dst

-- 039. 有向非巡回グラフ（DAG）のトポロジカルソート（カーンのアルゴリズム）
def k039_topoSort (g : AdjGraph) : List Nat :=
  let nodes := g.map Prod.fst
  let inDeg (v : Nat) : Nat :=
    g.foldl (fun acc (_, ns) => if ns.contains v then acc + 1 else acc) 0
  let rec go (rem : List Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let activeG := g.filter (fun (u, _) => rem.contains u)
      let curInDeg (v : Nat) : Nat :=
        activeG.foldl (fun s (_, ns) => if ns.contains v then s + 1 else s) 0
      match rem.find? (fun u => curInDeg u == 0) with
      | none => acc.reverse
      | some u => go (rem.erase u) (u :: acc) f
  let _ := inDeg
  go nodes [] (nodes.length + 1)

-- Specification theorems (added refinement).
theorem thm021_foldl_append {α β : Type} (f : β → α → β) (init : β) (xs ys : List α) : k021_foldl f init (xs ++ ys) = k021_foldl f (k021_foldl f init xs) ys := by induction xs generalizing init with | nil => rfl | cons x xs ih => exact ih (init := f init x)
theorem thm021_map_append {α β : Type} (f : α → β) (xs ys : List α) : k023_map f (xs ++ ys) = k023_map f xs ++ k023_map f ys := by induction xs with | nil => rfl | cons x xs ih => simp [k023_map, ih]
theorem thm021_filter_append {α : Type} (p : α → Bool) (xs ys : List α) : k024_filter p (xs ++ ys) = k024_filter p xs ++ k024_filter p ys := by induction xs with | nil => rfl | cons x xs ih => by_cases h : p x <;> simp [k024_filter, h, ih]
theorem thm021_zip_nil_left {α β : Type} (ys : List β) : k025_zip ([] : List α) ys = [] := rfl
theorem thm021_reverse_singleton {α : Type} (x : α) : k026_reverse [x] = [x] := rfl
-- 040. 連結成分分解（無向グラフ想定）
def k040_connectedComponents (g : AdjGraph) : List (List Nat) :=
  let nodes := g.map Prod.fst
  let rec go (rem : List Nat) (comps : List (List Nat)) (fuel : Nat) : List (List Nat) :=
    match fuel, rem with
    | 0, _ => comps.reverse
    | _, [] => comps.reverse
    | f + 1, u :: _ =>
      let comp := k036_graphBFS g u
      let rem' := rem.filter (fun x => !comp.contains x)
      go rem' (comp :: comps) f
  go nodes [] (nodes.length + 1)
