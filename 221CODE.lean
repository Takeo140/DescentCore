-- License Apache-2.0  Takeo Yamamoto
-- Union-Find（素集合データ構造, 221〜223共通）
structure DSU where
  parent : Array Nat
  size : Array Nat

def mkDSU (n : Nat) : DSU :=
  { parent := Array.ofFn (n := n) (fun i => i.val)
  , size := Array.replicate n 1 }

-- 221. Union-Find の根探索（経路圧縮付き）
def k221_dsuFind (dsu : DSU) (x : Nat) : Nat × DSU :=
  if x >= dsu.parent.size then (x, dsu)
  else
    let rec go (cur : Nat) (fuel : Nat) (p : Array Nat) : Nat × Array Nat :=
      match fuel with
      | 0 => (cur, p)
      | f + 1 =>
        let par := p[cur]!
        if par == cur then (cur, p)
        else
          let (root, p') := go par f p
          (root, p'.setIfInBounds cur root)
    let (root, parent') := go x (dsu.parent.size + 1) dsu.parent
    (root, { dsu with parent := parent' })

-- 222. Union-Find の集合併合（サイズによる併合）
def k222_dsuUnion (dsu : DSU) (x y : Nat) : DSU :=
  let (rx, dsu1) := k221_dsuFind dsu x
  let (ry, dsu2) := k221_dsuFind dsu1 y
  if rx == ry || rx >= dsu2.parent.size || ry >= dsu2.parent.size then dsu2
  else
    let sx := dsu2.size[rx]!
    let sy := dsu2.size[ry]!
    if sx < sy then
      { parent := dsu2.parent.setIfInBounds rx ry
      , size := dsu2.size.setIfInBounds ry (sx + sy) }
    else
      { parent := dsu2.parent.setIfInBounds ry rx
      , size := dsu2.size.setIfInBounds rx (sx + sy) }

-- 223. Union-Find の同値連結判定
def k223_dsuSame (dsu : DSU) (x y : Nat) : Bool × DSU :=
  let (rx, dsu1) := k221_dsuFind dsu x
  let (ry, dsu2) := k221_dsuFind dsu1 y
  (rx == ry, dsu2)

-- 重み付き有向エッジとグラフ（224〜227共通）
structure WEdge where
  src : Nat
  dst : Nat
  weight : Int

-- 224. ベルマン・フォード法による単一始点最短経路長
def k224_bellmanFord (numNodes : Nat) (edges : List WEdge) (start : Nat) : Array (Option Int) :=
  if numNodes == 0 || start >= numNodes then #[]
  else
    let dist0 : Array (Option Int) := (Array.replicate numNodes none).setIfInBounds start (some 0)
    (List.range (numNodes - 1)).foldl (fun dist _ =>
      edges.foldl (fun dist e =>
        if e.src < numNodes && e.dst < numNodes then
          match dist.getD e.src none with
          | none => dist
          | some du =>
            let cand := du + e.weight
            match dist.getD e.dst none with
            | none => dist.setIfInBounds e.dst (some cand)
            | some dv => if cand < dv then dist.setIfInBounds e.dst (some cand) else dist
        else dist) dist) dist0

-- 225. 負閉路検出（ベルマン・フォード追加1緩和判定）
def k225_hasNegativeCycle (numNodes : Nat) (edges : List WEdge) (start : Nat) : Bool :=
  let dist := k224_bellmanFord numNodes edges start
  edges.any fun e =>
    if e.src < numNodes && e.dst < numNodes then
      match dist[e.src]!, dist[e.dst]! with
      | some du, some dv => du + e.weight < dv
      | _, _ => false
    else false

-- 226. ワーシャル・フロイド法による全点対最短距離行列
def k226_floydWarshall (n : Nat) (edges : List WEdge) : Array (Array (Option Int)) :=
  Id.run do
    let mut mat : Array (Array (Option Int)) :=
      Array.ofFn (n := n) fun i =>
        Array.ofFn (n := n) fun j =>
          if i.val == j.val then some 0 else none
    for e in edges do
      if e.src < n && e.dst < n then
        let cur := mat[e.src]![e.dst]!
        let best := match cur with | none => some e.weight | some w => some (min w e.weight)
        mat := mat.setIfInBounds e.src (mat[e.src]!.setIfInBounds e.dst best)
    for k in [0:n] do
      for i in [0:n] do
        for j in [0:n] do
          match mat[i]![k]!, mat[k]![j]! with
          | some dik, some dkj =>
            let through := dik + dkj
            let updated := match mat[i]![j]! with
              | none => some through
              | some dij => some (min dij through)
            mat := mat.setIfInBounds i (mat[i]!.setIfInBounds j updated)
          | _, _ => pure ()
    return mat

-- 227. クラスカル法による最小全域木（MST）エッジ抽出
def k227_kruskalMST (numNodes : Nat) (edges : List WEdge) : List WEdge :=
  let sorted := edges.mergeSort (fun a b => a.weight ≤ b.weight)
  let initDsu := mkDSU numNodes
  let rec go (es : List WEdge) (dsu : DSU) (acc : List WEdge) : List WEdge :=
    match es with
    | [] => acc.reverse
    | e :: rest =>
      let (same, dsu') := k223_dsuSame dsu e.src e.dst
      if same then go rest dsu' acc
      else go rest (k222_dsuUnion dsu' e.src e.dst) (e :: acc)
  go sorted initDsu []

-- 228. 有向グラフの閉路検出（入次数削減による判定）
def k228_hasDirectedCycle (numNodes : Nat) (edges : List (Nat × Nat)) : Bool :=
  Id.run do
    let mut indeg := Array.replicate numNodes 0
    for (_, v) in edges do
      if v < numNodes then
        indeg := indeg.setIfInBounds v (indeg[v]! + 1)
    let mut queue : List Nat := []
    for i in [0:numNodes] do
      if indeg[i]! == 0 then queue := i :: queue
    let mut visited := 0
    let mut fuel := numNodes + 1
    while fuel > 0 && !queue.isEmpty do
      fuel := fuel - 1
      match queue with
      | [] => pure ()
      | u :: rest =>
        queue := rest
        visited := visited + 1
        for (src, dst) in edges do
          if src == u && dst < numNodes then
            let d := indeg[dst]! - 1
            indeg := indeg.setIfInBounds dst d
            if d == 0 then queue := dst :: queue
    return visited < numNodes

-- 229. 二部グラフ判定（2彩色 BFS カーネル）
def k229_isBipartite (numNodes : Nat) (adj : Array (List Nat)) : Bool :=
  Id.run do
    let mut color : Array Int := Array.replicate numNodes (-1)
    for start in [0:numNodes] do
      if color[start]! == -1 then
        color := color.setIfInBounds start 0
        let mut queue := [start]
        let mut fuel := numNodes * numNodes + 1
        while fuel > 0 && !queue.isEmpty do
          fuel := fuel - 1
          match queue with
          | [] => pure ()
          | u :: rest =>
            queue := rest
            let cu := color[u]!
            for v in adj[u]! do
              if v < numNodes then
                if color[v]! == -1 then
                  color := color.setIfInBounds v (1 - cu)
                  queue := queue ++ [v]
                else if color[v]! == cu then
                  return false
    return true

-- トライ木（Prefix Tree）定義（230〜232共通）
inductive Trie where
  | node : Bool → List (Char × Trie) → Trie

def emptyTrie : Trie := .node false []

-- 230. トライ木への単語挿入
def k230_trieInsert (word : List Char) (t : Trie) : Trie :=
  match word, t with
  | [], .node _ children => .node true children
  | c :: cs, .node endFlag children =>
    let rec updateChildren : List (Char × Trie) → List (Char × Trie)
      | [] => [(c, k230_trieInsert cs emptyTrie)]
      | (ch, sub) :: rest =>
        if ch == c then (ch, k230_trieInsert cs sub) :: rest
        else (ch, sub) :: updateChildren rest
    .node endFlag (updateChildren children)

-- 231. トライ木の完全一致検索
def k231_trieSearch (word : List Char) (t : Trie) : Bool :=
  match word, t with
  | [], .node endFlag _ => endFlag
  | c :: cs, .node _ children =>
    match children.find? (fun p => p.fst == c) with
    | some (_, sub) => k231_trieSearch cs sub
    | none => false

-- 232. トライ木の前方一致（接頭辞存在）検索
def k232_trieStartsWith (pref : List Char) (t : Trie) : Bool :=
  match pref, t with
  | [], _ => true
  | c :: cs, .node _ children =>
    match children.find? (fun p => p.fst == c) with
    | some (_, sub) => k232_trieStartsWith cs sub
    | none => false

-- 二分ヒープ（最小ヒープ配列表現, 233〜234共通）
-- 233. 最小ヒープへの要素挿入（sift-up）
def k233_heapPush (heap : Array Int) (val : Int) : Array Int :=
  Id.run do
    let mut h := heap.push val
    let mut idx := h.size - 1
    while idx > 0 do
      let par := (idx - 1) / 2
      if h[idx]! < h[par]! then
        let tmp := h[par]!
        h := h.setIfInBounds par h[idx]!
        h := h.setIfInBounds idx tmp
        idx := par
      else
        idx := 0
    return h

-- 234. 最小ヒープからの最小要素取り出し（sift-down）
def k234_heapPop (heap : Array Int) : Option (Int × Array Int) :=
  if heap.size == 0 then none
  else if heap.size == 1 then some (heap[0]!, #[])
  else Id.run do
    let top := heap[0]!
    let last := heap[heap.size - 1]!
    let mut h := heap.pop.setIfInBounds 0 last
    let mut idx := 0
    let mut done := false
    while !done do
      let l := 2 * idx + 1
      let r := 2 * idx + 2
      let mut smallest := idx
      if l < h.size && h[l]! < h[smallest]! then smallest := l
      if r < h.size && h[r]! < h[smallest]! then smallest := r
      if smallest != idx then
        let tmp := h[idx]!
        h := h.setIfInBounds idx h[smallest]!
        h := h.setIfInBounds smallest tmp
        idx := smallest
      else
        done := true
    return some (top, h)

-- 235. 2分木（KTree）の葉ノード数カウント
inductive GTree (α : Type) where
  | leaf : GTree α
  | node : GTree α → α → GTree α → GTree α

def k235_leafCount {α : Type} : GTree α → Nat
  | .leaf => 1
  | .node l _ r => k235_leafCount l + k235_leafCount r

-- 236. 2分木の最小深さ（根から最も近い葉までの距離）
def k236_minDepth {α : Type} : GTree α → Nat
  | .leaf => 0
  | .node .leaf _ r => 1 + k236_minDepth r
  | .node l _ .leaf => 1 + k236_minDepth l
  | .node l _ r => 1 + min (k236_minDepth l) (k236_minDepth r)

-- 237. 2分木の値集約畳み込み（foldTree）
def k237_foldTree {α β : Type} (emptyVal : β) (combine : β → α → β → β) : GTree α → β
  | .leaf => emptyVal
  | .node l v r => combine (k237_foldTree emptyVal combine l) v (k237_foldTree emptyVal combine r)

-- 238. リスト表現集合の直積（Cartesian Product）
def k238_cartesianProduct {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.foldr (fun x acc => ys.map (fun y => (x, y)) ++ acc) []

-- 239. リスト表現集合の冪集合（Power Set）
def k239_powerSet {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let sub := k239_powerSet xs
    sub ++ sub.map (fun s => x :: s)

-- Specification theorems (added refinement).
theorem thm221_dsuSame_self_example : (k223_dsuSame (mkDSU 3) 1 1).1 = true := rfl
theorem thm221_dsuSame_distinct_example : (k223_dsuSame (mkDSU 3) 0 1).1 = false := rfl
theorem thm221_dsuUnion_same_example : (k223_dsuSame (k222_dsuUnion (mkDSU 3) 0 1) 0 1).1 = true := rfl
theorem thm221_bellmanFord_zero_nodes (edges : List WEdge) (start : Nat) : k224_bellmanFord 0 edges start = #[] := by simp [k224_bellmanFord]
theorem thm221_bellmanFord_example : k224_bellmanFord 2 [{ src := 0, dst := 1, weight := 5 }] 0 = #[some 0, some 5] := by decide
-- 240. 順列生成カーネル（Permutations）
def k240_permutations {α : Type} (xs : List α) : List (List α) :=
  let rec insertAll (x : α) : List α → List (List α)
    | [] => [[x]]
    | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (fun zs => y :: zs)
  xs.foldr (fun x acc => acc.foldr (fun p res => insertAll x p ++ res) []) [[]]
