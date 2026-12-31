-- License Apache-2.0  Takeo Yamamoto
-- 2次元・3次元整数点および線分構造体（441〜460共通）
structure Pt2 where
  x : Int
  y : Int
  deriving BEq, DecidableEq, Repr

structure Pt3 where
  x : Int
  y : Int
  z : Int
  deriving BEq, DecidableEq, Repr

structure Seg2 where
  p : Pt2
  q : Pt2
  deriving BEq, Repr

-- 441. 3点を通る外接円内判定（InCircle 行列式テスト: ドロネー三角分割の核心条件）
def k441_inCircle2D (a b c d : Pt2) : Int :=
  let ax := a.x - d.x; let ay := a.y - d.y
  let bx := b.x - d.x; let by_ := b.y - d.y
  let cx := c.x - d.x; let cy := c.y - d.y
  let a2 := ax * ax + ay * ay
  let b2 := bx * bx + by_ * by_
  let c2 := cx * cx + cy * cy
  a2 * (bx * cy - by_ * cx) -
  b2 * (ax * cy - ay * cx) +
  c2 * (ax * by_ - ay * bx)

-- 442. ドロネー辺フリップ判定（対角線置換により最小内角最大化が成立するか）
def k442_shouldFlipDelaunay (a b c d : Pt2) : Bool :=
  let orient := (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)
  let inc := k441_inCircle2D a b c d
  if orient > 0 then inc > 0 else inc < 0

-- 443. 2次元 KD木（K-Dimensional Tree）の構築カーネル
inductive KDTree2 where
  | empty : KDTree2
  | node : Pt2 → Bool → KDTree2 → KDTree2 → KDTree2 -- splitX = true なら x 軸分割

def k443_buildKDTree2 (pts : List Pt2) : KDTree2 :=
  let rec go (ps : List Pt2) (splitX : Bool) (fuel : Nat) : KDTree2 :=
    match fuel, ps with
    | 0, _ | _, [] => .empty
    | f + 1, _ =>
      let sorted := ps.mergeSort fun a b =>
        if splitX then a.x ≤ b.x else a.y ≤ b.y
      let mid := sorted.length / 2
      match sorted[mid]? with
      | none => .empty
      | some pivot =>
        let left := sorted.take mid
        let right := sorted.drop (mid + 1)
        .node pivot splitX (go left (!splitX) f) (go right (!splitX) f)
  go pts true (pts.length + 1)

-- 444. 2次元 KD木による最近傍探索（Nearest Neighbor Search, 2乗距離）
def k444_kdNearest (tree : KDTree2) (target : Pt2) : Option (Pt2 × Int) :=
  let distSq (a b : Pt2) : Int :=
    let dx := a.x - b.x; let dy := a.y - b.y; dx * dx + dy * dy
  let rec search (t : KDTree2) (best : Option (Pt2 × Int)) : Option (Pt2 × Int) :=
    match t with
    | .empty => best
    | .node pt splitX left right =>
      let d := distSq pt target
      let best1 := match best with
        | none => some (pt, d)
        | some (_, bd) => if d < bd then some (pt, d) else best
      let diff := if splitX then target.x - pt.x else target.y - pt.y
      let (nearChild, farChild) := if diff ≤ 0 then (left, right) else (right, left)
      let best2 := search nearChild best1
      let planeDistSq := diff * diff
      let needFar := match best2 with
        | none => true
        | some (_, bd) => planeDistSq < bd
      if needFar then search farChild best2 else best2
  search tree none

-- 445. 2次元 KD木による矩形領域範囲検索（Orthogonal Range Search）
def k445_kdRangeQuery (tree : KDTree2) (minX maxX minY maxY : Int) : List Pt2 :=
  let inBox (p : Pt2) : Bool :=
    minX ≤ p.x && p.x ≤ maxX && minY ≤ p.y && p.y ≤ maxY
  let rec go : KDTree2 → List Pt2
    | .empty => []
    | .node pt splitX left right =>
      let here := if inBox pt then [pt] else []
      let goLeft := if splitX then minX ≤ pt.x else minY ≤ pt.y
      let goRight := if splitX then pt.x ≤ maxX else pt.y ≤ maxY
      let lRes := if goLeft then go left else []
      let rRes := if goRight then go right else []
      here ++ lRes ++ rRes
  go tree

-- 446. 平面走査法（Sweep Line）による線分集合の全交差ペア列挙
def k446_sweepLineIntersections (segs : Array Seg2) : List (Nat × Nat) :=
  let orient (a b c : Pt2) : Int :=
    (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)
  let onSeg (p q r : Pt2) : Bool :=
    min p.x r.x ≤ q.x && q.x ≤ max p.x r.x &&
    min p.y r.y ≤ q.y && q.y ≤ max p.y r.y
  let intersect (s1 s2 : Seg2) : Bool :=
    let a := s1.p; let b := s1.q; let c := s2.p; let d := s2.q
    if max a.x b.x < min c.x d.x || max c.x d.x < min a.x b.x ||
       max a.y b.y < min c.y d.y || max c.y d.y < min a.y b.y then false
    else
      let o1 := orient a b c; let o2 := orient a b d
      let o3 := orient c d a; let o4 := orient c d b
      if (o1 > 0 && o2 < 0 || o1 < 0 && o2 > 0) &&
         (o3 > 0 && o4 < 0 || o3 < 0 && o4 > 0) then true
      else (o1 == 0 && onSeg a c b) || (o2 == 0 && onSeg a d b) ||
           (o3 == 0 && onSeg c a d) || (o4 == 0 && onSeg c b d)
  let indexed := (List.range segs.size).map fun i =>
    let s := segs[i]!
    let minX := min s.p.x s.q.x
    let maxX := max s.p.x s.q.x
    (i, minX, maxX, s)
  let sorted := indexed.mergeSort fun a b => a.2.1 ≤ b.2.1
  let rec sweep : List (Nat × Int × Int × Seg2) → List (Nat × Nat) → List (Nat × Nat)
    | [], acc => acc.reverse
    | (i, _, maxXi, si) :: rest, acc =>
      let active := rest.takeWhile fun (_, minXj, _, _) => minXj ≤ maxXi
      let hits := active.foldl (fun a (j, _, _, sj) =>
        if intersect si sj then (min i j, max i j) :: a else a) acc
      sweep rest hits
  sweep sorted []

-- 447. 座標圧縮（Coordinate Compression: 1次元座標の密ランク配列化）
def k447_coordCompress (xs : Array Int) : Array Nat × Array Int :=
  let uniqSorted := (xs.toList.mergeSort (fun a b => a ≤ b)).eraseDups.toArray
  let rankOf (v : Int) : Nat :=
    let rec bsearch (lo hi : Nat) : Nat :=
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if uniqSorted[mid]! < v then bsearch (mid + 1) hi
        else bsearch lo mid
    bsearch 0 uniqSorted.size
  (xs.map rankOf, uniqSorted)

-- 448. 平面走査法による複数軸並行矩形の和集合総面積（Klee's Measure Problem 2D）
structure Rect2I where
  x1 : Int
  y1 : Int
  x2 : Int
  y2 : Int

def k448_rectanglesUnionArea (rects : Array Rect2I) : Int :=
  let valid := rects.filter fun r => r.x1 < r.x2 && r.y1 < r.y2
  if valid.size == 0 then 0
  else Id.run do
    let mut xs : List Int := []
    for r in valid do
      xs := r.x1 :: r.x2 :: xs
    let sortedX := (xs.mergeSort (fun a b => a ≤ b)).eraseDups.toArray
    let mut totalArea : Int := 0
    for i in [0:sortedX.size - 1] do
      let xL := sortedX[i]!
      let xR := sortedX[i + 1]!
      let dx := xR - xL
      if dx > 0 then
        let mut yIntervals : List (Int × Int) := []
        for r in valid do
          if r.x1 ≤ xL && xR ≤ r.x2 then
            yIntervals := (r.y1, r.y2) :: yIntervals
        let sortedY := yIntervals.mergeSort fun a b =>
          if a.1 != b.1 then a.1 < b.1 else a.2 ≤ b.2
        let mut coveredY : Int := 0
        let mut curStart : Option Int := none
        let mut curEnd : Int := 0
        for (y1, y2) in sortedY do
          match curStart with
          | none =>
            curStart := some y1
            curEnd := y2
          | some s =>
            if y1 ≤ curEnd then
              curEnd := max curEnd y2
            else
              coveredY := coveredY + (curEnd - s)
              curStart := some y1
              curEnd := y2
        match curStart with
        | some s => coveredY := coveredY + (curEnd - s)
        | none => pure ()
        totalArea := totalArea + dx * coveredY
    return totalArea

-- 449. 偏角ソート（基準点 O まわりの反時計回り全周角度順序比較）
def k449_polarAngleCmp (origin a b : Pt2) : Bool :=
  let ax := a.x - origin.x; let ay := a.y - origin.y
  let bx := b.x - origin.x; let by_ := b.y - origin.y
  let halfA := ay > 0 || (ay == 0 && ax ≥ 0)
  let halfB := by_ > 0 || (by_ == 0 && bx ≥ 0)
  if halfA != halfB then halfA
  else
    let cross := ax * by_ - ay * bx
    if cross != 0 then cross > 0
    else ax * ax + ay * ay ≤ bx * bx + by_ * by_

-- 450. サザーランド・ホッジマン法（凸多角形クリッピングウィンドウによる折れ線切断）
def k450_clipPolygonHalfPlane (poly : Array Pt2) (lineA lineB : Pt2) : Array Pt2 :=
  let n := poly.size
  if n == 0 then #[]
  else
    let isInside (p : Pt2) : Bool :=
      (lineB.x - lineA.x) * (p.y - lineA.y) - (lineB.y - lineA.y) * (p.x - lineA.x) ≥ 0
    let intersectLine (s e : Pt2) : Pt2 :=
      let dx1 := lineB.x - lineA.x; let dy1 := lineB.y - lineA.y
      let dx2 := e.x - s.x; let dy2 := e.y - s.y
      let denom := dx1 * dy2 - dy1 * dx2
      if denom == 0 then s
      else
        let num := (s.x - lineA.x) * dy1 - (s.y - lineA.y) * dx1
        ⟨s.x + (num * dx2) / denom, s.y + (num * dy2) / denom⟩
    Id.run do
      let mut out : Array Pt2 := #[]
      for i in [0:n] do
        let curr := poly[i]!
        let prev := poly[(i + n - 1) % n]!
        let inCurr := isInside curr
        let inPrev := isInside prev
        if inCurr then
          if !inPrev then out := out.push (intersectLine prev curr)
          out := out.push curr
        else if inPrev then
          out := out.push (intersectLine prev curr)
      return out

-- 451. 凸多角形内の点包含二分探索（O(log n) 対数時間判定）
def k451_pointInConvexPolygon (poly : Array Pt2) (pt : Pt2) : Bool :=
  let n := poly.size
  if n < 3 then false
  else
    let orient (a b c : Pt2) : Int :=
      (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)
    let p0 := poly[0]!
    if orient p0 poly[1]! pt < 0 || orient p0 poly[n - 1]! pt > 0 then false
    else
      let rec bsearch (lo hi : Nat) : Nat :=
        if lo + 1 ≥ hi then lo
        else
          let mid := (lo + hi) / 2
          if orient p0 poly[mid]! pt ≥ 0 then bsearch mid hi
          else bsearch lo mid
      let idx := bsearch 1 (n - 1)
      orient poly[idx]! poly[idx + 1]! pt ≥ 0

-- 452. 3次元ベクトルのスカラー三重積（平行六面体の符号付き体積）
def k452_scalarTriple3D (a b c : Pt3) : Int :=
  a.x * (b.y * c.z - b.z * c.y) -
  a.y * (b.x * c.z - b.z * c.x) +
  a.z * (b.x * c.y - b.y * c.x)

-- 453. 4点の同一平面判定（Coplanarity Test in 3D）
def k453_areCoplanar3D (a b c d : Pt3) : Bool :=
  let ab : Pt3 := ⟨b.x - a.x, b.y - a.y, b.z - a.z⟩
  let ac : Pt3 := ⟨c.x - a.x, c.y - a.y, c.z - a.z⟩
  let ad : Pt3 := ⟨d.x - a.x, d.y - a.y, d.z - a.z⟩
  k452_scalarTriple3D ab ac ad == 0

-- 454. 3次元四面体の符号付き体積の6倍（6 * Signed Volume）
def k454_tetrahedronVolume6x (a b c d : Pt3) : Int :=
  let ab : Pt3 := ⟨b.x - a.x, b.y - a.y, b.z - a.z⟩
  let ac : Pt3 := ⟨c.x - a.x, c.y - a.y, c.z - a.z⟩
  let ad : Pt3 := ⟨d.x - a.x, d.y - a.y, d.z - a.z⟩
  k452_scalarTriple3D ab ac ad

-- 455. 点と線分の最短距離の2乗（有理数分子・分母ペア: (num, denom)）
def k455_pointSegmentDistSqRational (p a b : Pt2) : Int × Int :=
  let abx := b.x - a.x; let aby := b.y - a.y
  let apx := p.x - a.x; let apy := p.y - a.y
  let abLenSq := abx * abx + aby * aby
  if abLenSq == 0 then (apx * apx + apy * apy, 1)
  else
    let dot := apx * abx + apy * aby
    if dot ≤ 0 then (apx * apx + apy * apy, 1)
    else if dot ≥ abLenSq then
      let bpx := p.x - b.x; let bpy := p.y - b.y
      (bpx * bpx + bpy * bpy, 1)
    else
      let cross := apx * aby - apy * abx
      (cross * cross, abLenSq)

-- 456. 空間ハッシュグリッド（Uniform Spatial Hash Grid）セル座標・キー生成
def k456_spatialHashCell (cellSize : Int) (p : Pt2) : Int × Int :=
  if cellSize ≤ 0 then (p.x, p.y)
  else (p.x / cellSize, p.y / cellSize)

-- 457. 四分木（Quadtree）空間分割構造体の構築と点挿入
inductive QuadTree where
  | empty : QuadTree
  | leaf : Pt2 → QuadTree
  | internal : Int → Int → QuadTree → QuadTree → QuadTree → QuadTree → QuadTree
  -- centerX, centerY, NW, NE, SW, SE

def k457_quadInsert (minX maxX minY maxY : Int) (pt : Pt2) : QuadTree → QuadTree
  | .empty => .leaf pt
  | .leaf existing =>
    if existing == pt then .leaf existing
    else
      let cx := (minX + maxX) / 2
      let cy := (minY + maxY) / 2
      let ins (q : QuadTree) (p : Pt2) : QuadTree :=
        if p.x ≤ cx then
          if p.y > cy then k457_quadInsert minX cx (cy + 1) maxY p q
          else k457_quadInsert minX cx minY cy p q
        else
          if p.y > cy then k457_quadInsert (cx + 1) maxX (cy + 1) maxY p q
          else k457_quadInsert (cx + 1) maxX minY cy p q
      let t0 := QuadTree.internal cx cy .empty .empty .empty .empty
      ins (ins t0 existing) pt
  | .internal cx cy nw ne sw se =>
    if pt.x ≤ cx then
      if pt.y > cy then .internal cx cy (k457_quadInsert minX cx (cy + 1) maxY pt nw) ne sw se
      else .internal cx cy nw ne (k457_quadInsert minX cx minY cy pt sw) se
    else
      if pt.y > cy then .internal cx cy nw (k457_quadInsert (cx + 1) maxX (cy + 1) maxY pt ne) sw se
      else .internal cx cy nw ne sw (k457_quadInsert (cx + 1) maxX minY cy pt se)

-- 458. ミンコフスキー和（2つの凸多角形の回転キャリパー法による厳密和集合頂点列）
def k458_minkowskiSumConvex (polyA polyB : Array Pt2) : Array Pt2 :=
  let na := polyA.size; let nb := polyB.size
  if na == 0 || nb == 0 then #[]
  else
    let lowestIdx (p : Array Pt2) : Nat :=
      Id.run do
        let mut best := 0
        for i in [1:p.size] do
          if p[i]!.y < p[best]!.y || (p[i]!.y == p[best]!.y && p[i]!.x < p[best]!.x) then
            best := i
        return best
    let ia0 := lowestIdx polyA
    let ib0 := lowestIdx polyB
    Id.run do
      let mut i := 0
      let mut j := 0
      let mut res : Array Pt2 := #[]
      while i < na || j < nb do
        let aCur := polyA[(ia0 + i) % na]!
        let bCur := polyB[(ib0 + j) % nb]!
        res := res.push ⟨aCur.x + bCur.x, aCur.y + bCur.y⟩
        let aNext := polyA[(ia0 + i + 1) % na]!
        let bNext := polyB[(ib0 + j + 1) % nb]!
        let eax := aNext.x - aCur.x; let eay := aNext.y - aCur.y
        let ebx := bNext.x - bCur.x; let eby := bNext.y - bCur.y
        let cross := eax * eby - eay * ebx
        if i < na && (j ≥ nb || cross ≥ 0) then i := i + 1
        if j < nb && (i ≥ na || cross ≤ 0) then j := j + 1
      return res

-- 459. 離散ボロノイ図（2次元格子点における最近傍母点インデックス割り当て）
def k459_discreteVoronoiGrid (width height : Nat) (sites : Array Pt2) : Array (Array Nat) :=
  Array.ofFn (n := height) fun r =>
    Array.ofFn (n := width) fun c =>
      if sites.size == 0 then 0
      else Id.run do
        let px : Int := Int.ofNat c.val
        let py : Int := Int.ofNat r.val
        let mut bestIdx := 0
        let dx0 := px - sites[0]!.x; let dy0 := py - sites[0]!.y
        let mut bestDist := dx0 * dx0 + dy0 * dy0
        for s in [1:sites.size] do
          let dx := px - sites[s]!.x; let dy := py - sites[s]!.y
          let d := dx * dx + dy * dy
          if d < bestDist then
            bestDist := d
            bestIdx := s
        return bestIdx

-- Specification theorems (added refinement).
theorem thm441_inCircle2D_self (a b c : Pt2) : k441_inCircle2D a b c a = 0 := by cases a; cases b; cases c; simp [k441_inCircle2D]; ring
theorem thm441_buildKDTree2_nil : k443_buildKDTree2 [] = .empty := rfl
theorem thm441_kdNearest_empty (target : Pt2) : k444_kdNearest .empty target = none := rfl
-- 460. ラマー・ダグラス・ポイカー法（Ramer-Douglas-Peucker 折れ線単純化カーネル）
def k460_douglasPeucker (pts : Array Pt2) (epsSq : Int) : Array Pt2 :=
  let rec simplify (lo hi : Nat) (fuel : Nat) : List Pt2 :=
    match fuel with
    | 0 => [pts[lo]!, pts[hi]!]
    | f + 1 =>
      if hi ≤ lo + 1 then [pts[lo]!]
      else Id.run do
        let a := pts[lo]!
        let b := pts[hi]!
        let mut maxNum : Int := -1
        let mut maxDen : Int := 1
        let mut splitIdx := lo
        for i in [lo + 1:hi] do
          let (num, den) := k455_pointSegmentDistSqRational pts[i]! a b
          if maxNum < 0 || num * maxDen > maxNum * den then
            maxNum := num
            maxDen := den
            splitIdx := i
        if maxNum > epsSq * maxDen && splitIdx > lo && splitIdx < hi then
          return simplify lo splitIdx f ++ simplify splitIdx hi f
        else
          return [pts[lo]!]
  if pts.size ≤ 2 then pts
  else (simplify 0 (pts.size - 1) (pts.size + 1) ++ [pts[pts.size - 1]!]).toArray
