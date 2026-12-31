-- License Apache-2.0  Takeo Yamamoto
-- 2次元整数点構造体（369〜375共通）
structure Point2I where
  x : Int
  y : Int
  deriving BEq, DecidableEq, Repr

-- 361. 1次元有限インパルス応答（FIR）フィルタ
def k361_firFilter (coeffs signal : Array Int) : Array Int :=
  if coeffs.size == 0 || signal.size < coeffs.size then #[]
  else
    let outLen := signal.size - coeffs.size + 1
    Array.ofFn (n := outLen) fun i =>
      Id.run do
        let mut acc : Int := 0
        for k in [0:coeffs.size] do
          acc := acc + coeffs[k]! * signal[i.val + coeffs.size - 1 - k]!
        return acc

-- 362. 1次元無限インパルス応答（IIR）フィルタ（直接形I、固定小数点スケール）
def k362_iirFilter (scale : Int) (b a signal : Array Int) : Array Int :=
  if signal.size == 0 || b.size == 0 || a.size == 0 || a[0]! == 0 then #[]
  else Id.run do
    let a0 := a[0]!
    let mut y := Array.replicate signal.size 0
    for n in [0:signal.size] do
      let mut acc : Int := 0
      for i in [0:b.size] do
        if i ≤ n then
          acc := acc + b[i]! * signal[n - i]!
      for j in [1:a.size] do
        if j ≤ n then
          acc := acc - a[j]! * y[n - j]!
      y := y.set! n ((acc * scale) / a0)
    return y

-- 363. 1次元メディアンフィルタ（奇数窓幅 w による非線形ノイズ除去）
def k363_medianFilter1D (w : Nat) (signal : Array Int) : Array Int :=
  if w == 0 || signal.size < w then #[]
  else
    let outLen := signal.size - w + 1
    Array.ofFn (n := outLen) fun i =>
      let slice := Array.ofFn (n := w) fun k => signal[i.val + k.val]!
      let sorted := (slice.toList.mergeSort (fun x y => x ≤ y)).toArray
      sorted[w / 2]!

-- 364. ゼロ交差率（ZCR: 符号反転回数のカウント）
def k364_zeroCrossingCount (signal : Array Int) : Nat :=
  if signal.size < 2 then 0
  else Id.run do
    let mut count : Nat := 0
    for i in [0:signal.size - 1] do
      let a := signal[i]!
      let b := signal[i + 1]!
      if (a ≥ 0 && b < 0) || (a < 0 && b ≥ 0) then
        count := count + 1
    return count

-- 365. 離散フーリエ変換（DFT）整数cos/sinテーブルベース実部・虚部計算
def k365_dftBin (cosRow sinRow signal : Array Int) (scale : Int) : Int × Int :=
  let n := min signal.size (min cosRow.size sinRow.size)
  Id.run do
    let mut re : Int := 0
    let mut im : Int := 0
    for k in [0:n] do
      re := re + signal[k]! * cosRow[k]!
      im := im - signal[k]! * sinRow[k]!
    return (re / scale, im / scale)

-- 366. 1次元カルマンフィルタ（スカラー状態推定 1ステップ）
def k366_kalmanStep1D (scale q r xEst pEst zMeas : Int) : Int × Int :=
  let pPred := pEst + q
  let denom := pPred + r
  if denom == 0 then (xEst, pEst)
  else
    let kGain := (pPred * scale) / denom
    let xUpd := xEst + (kGain * (zMeas - xEst)) / scale
    let pUpd := ((scale - kGain) * pPred) / scale
    (xUpd, pUpd)

-- 367. 動的時間伸縮法（DTW: Dynamic Time Warping 最小累積コスト）
def k367_dtwDistance (s t : Array Int) : Int :=
  let n := s.size
  let m := t.size
  if n == 0 || m == 0 then 0
  else Id.run do
    let inf : Int := 1000000000000
    let mut dp := Array.replicate (n + 1) (Array.replicate (m + 1) inf)
    dp := dp.set! 0 (dp[0]!.set! 0 0)
    for i in [1:n + 1] do
      for j in [1:m + 1] do
        let cost : Int := Int.ofNat (s[i - 1]! - t[j - 1]!).natAbs
        let prev := min dp[i - 1]![j]! (min dp[i]![j - 1]! dp[i - 1]![j - 1]!)
        dp := dp.set! i (dp[i]!.set! j (cost + prev))
    return dp[n]![m]!

-- 368. 自己相関ピーク周期検出（最小ラグ minLag 〜 maxLag の最大自己相関ラグ）
def k368_pitchLagDetect (signal : Array Int) (minLag maxLag : Nat) : Nat :=
  let hi := min maxLag (signal.size / 2)
  if minLag == 0 || minLag > hi then 0
  else Id.run do
    let mut bestLag := minLag
    let mut bestScore : Int := -1000000000000
    for lag in [minLag:hi + 1] do
      let mut acc : Int := 0
      for i in [0:signal.size - lag] do
        acc := acc + signal[i]! * signal[i + lag]!
      if lag == minLag || acc > bestScore then
        bestScore := acc
        bestLag := lag
    return bestLag

-- 369. 3点の向き判定（CCW: 反時計回り > 0, 時計回り < 0, 共線 = 0）
def k369_orient2D (a b c : Point2I) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

-- 370. 2線分の交差判定（閉線分 AB と CD が共有点を持つか）
def k370_segmentsIntersect (a b c d : Point2I) : Bool :=
  let onSeg (p q r : Point2I) : Bool :=
    min p.x r.x ≤ q.x && q.x ≤ max p.x r.x &&
    min p.y r.y ≤ q.y && q.y ≤ max p.y r.y
  let o1 := k369_orient2D a b c
  let o2 := k369_orient2D a b d
  let o3 := k369_orient2D c d a
  let o4 := k369_orient2D c d b
  if (o1 > 0 && o2 < 0 || o1 < 0 && o2 > 0) &&
     (o3 > 0 && o4 < 0 || o3 < 0 && o4 > 0) then true
  else if o1 == 0 && onSeg a c b then true
  else if o2 == 0 && onSeg a d b then true
  else if o3 == 0 && onSeg c a d then true
  else if o4 == 0 && onSeg c b d then true
  else false

-- 371. 単純多角形の符号付き面積の2倍（靴紐の公式 Shoelace Formula）
def k371_polygonArea2x (poly : Array Point2I) : Int :=
  let n := poly.size
  if n < 3 then 0
  else Id.run do
    let mut acc : Int := 0
    for i in [0:n] do
      let p1 := poly[i]!
      let p2 := poly[(i + 1) % n]!
      acc := acc + (p1.x * p2.y - p2.x * p1.y)
    return acc

-- 372. 点の多角形内外判定（Ray Casting / 交差数法）
def k372_pointInPolygon (pt : Point2I) (poly : Array Point2I) : Bool :=
  let n := poly.size
  if n < 3 then false
  else Id.run do
    let mut inside := false
    for i in [0:n] do
      let a := poly[i]!
      let b := poly[(i + 1) % n]!
      if (a.y > pt.y) != (b.y > pt.y) then
        let lhs := (pt.x - a.x) * (b.y - a.y)
        let rhs := (b.x - a.x) * (pt.y - a.y)
        let cond := if b.y > a.y then lhs < rhs else lhs > rhs
        if cond then inside := !inside
    return inside

-- 373. アンドリューのモノトーンチェーン法による2次元凸包構築
def k373_convexHull (pts : Array Point2I) : Array Point2I :=
  let sorted := (pts.toList.mergeSort (fun a b =>
    if a.x != b.x then a.x < b.x else a.y ≤ b.y)).eraseDups
  if sorted.length ≤ 2 then sorted.toArray
  else
    let buildHalf (ps : List Point2I) : List Point2I :=
      ps.foldl (fun hull p =>
        let rec popWhile : List Point2I → List Point2I
          | b :: a :: rest =>
            if k369_orient2D a b p ≤ 0 then popWhile (a :: rest)
            else b :: a :: rest
          | h => h
        p :: popWhile hull
      ) []
    let lower := buildHalf sorted
    let upper := buildHalf sorted.reverse
    (lower.dropLast.reverse ++ upper.dropLast.reverse).toArray

-- 374. 回転キャリパー法（凸多角形の最遠点対距離の2乗 = 凸包の直径^2）
def k374_convexDiameterSq (hull : Array Point2I) : Int :=
  let n := hull.size
  if n < 2 then 0
  else if n == 2 then
    let dx := hull[0]!.x - hull[1]!.x
    let dy := hull[0]!.y - hull[1]!.y
    dx * dx + dy * dy
  else Id.run do
    let distSq (a b : Point2I) : Int :=
      let dx := a.x - b.x; let dy := a.y - b.y; dx * dx + dy * dy
    let mut j := 1
    let mut best : Int := 0
    for i in [0:n] do
      let ni := (i + 1) % n
      let mut moved := true
      while moved do
        let nj := (j + 1) % n
        let crossCur := (k369_orient2D hull[i]! hull[ni]! hull[j]!).natAbs
        let crossNext := (k369_orient2D hull[i]! hull[ni]! hull[nj]!).natAbs
        if crossNext > crossCur then
          j := nj
        else
          moved := false
      best := max best (max (distSq hull[i]! hull[j]!) (distSq hull[ni]! hull[j]!))
    return best

-- 375. 軸並行バウンディングボックス（AABB）重なり判定・交差矩形計算
structure AABB2I where
  minX : Int
  minY : Int
  maxX : Int
  maxY : Int
  deriving BEq

def k375_aabbIntersection (a b : AABB2I) : Option AABB2I :=
  let x0 := max a.minX b.minX
  let y0 := max a.minY b.minY
  let x1 := min a.maxX b.maxX
  let y1 := min a.maxY b.maxY
  if x0 ≤ x1 && y0 ≤ y1 then some ⟨x0, y0, x1, y1⟩ else none

-- 376. CNF（乗法標準形）命題論理式の単位伝播（Unit Propagation）カーネル
abbrev Literal := Int -- 正: 変数 i, 負: ¬(変数 i)
abbrev Clause := List Literal

def k376_unitPropagate (cnf : List Clause) (assign : List (Nat × Bool)) :
    Option (List Clause × List (Nat × Bool)) :=
  let litVal (l : Literal) (asg : List (Nat × Bool)) : Option Bool :=
    let v := l.natAbs
    match asg.find? (fun p => p.fst == v) with
    | none => none
    | some (_, b) => some (if l > 0 then b else !b)
  let simplify (cs : List Clause) (asg : List (Nat × Bool)) : Option (List Clause) :=
    cs.foldlM (fun acc cl =>
      let alreadyTrue := cl.any (fun l => litVal l asg == some true)
      if alreadyTrue then some acc
      else
        let rem := cl.filter (fun l => litVal l asg == none)
        if rem.isEmpty then none
        else some (rem :: acc)
    ) []
  let rec loop (cs : List Clause) (asg : List (Nat × Bool)) (fuel : Nat) :
      Option (List Clause × List (Nat × Bool)) :=
    match fuel with
    | 0 => some (cs, asg)
    | f + 1 =>
      match simplify cs asg with
      | none => none
      | some cs' =>
        match cs'.find? (fun cl => cl.length == 1) with
        | none => some (cs', asg)
        | some [unitLit] =>
          let varId := unitLit.natAbs
          let truth := unitLit > 0
          loop cs' ((varId, truth) :: asg) f
        | _ => some (cs', asg)
  loop cnf assign (cnf.length + 1)

-- 377. DPLL アルゴリズムによる SAT 充足可能性ソルバカーネル
def k377_dpllSolve (cnf : List Clause) : Option (List (Nat × Bool)) :=
  let rec solve (cs : List Clause) (asg : List (Nat × Bool)) (fuel : Nat) :
      Option (List (Nat × Bool)) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      match k376_unitPropagate cs asg with
      | none => none
      | some ([], asg') => some asg'
      | some (firstClause :: restClauses, asg') =>
        match firstClause with
        | [] => none
        | lit :: _ =>
          let v := lit.natAbs
          match solve (firstClause :: restClauses) ((v, true) :: asg') f with
          | some sol => some sol
          | none => solve (firstClause :: restClauses) ((v, false) :: asg') f
  solve cnf [] 256

-- 378. AC-3（アーク整合性アルゴリズム）有限領域制約伝播カーネル
def k378_ac3Propagate (domains : Array (List Int))
    (arcs : List (Nat × Nat × (Int → Int → Bool))) : Option (Array (List Int)) :=
  Id.run do
    let mut dom := domains
    let mut queue := arcs
    let mut fuel := arcs.length * 64 + 16
    while fuel > 0 && !queue.isEmpty do
      fuel := fuel - 1
      match queue with
      | [] => pure ()
      | (xi, xj, rel) :: rest =>
        queue := rest
        if xi < dom.size && xj < dom.size then
          let di := dom[xi]!
          let dj := dom[xj]!
          let di' := di.filter (fun vi => dj.any (fun vj => rel vi vj))
          if di'.isEmpty then
            return none
          if di'.length < di.length then
            dom := dom.set! xi di'
            for (xk, xl, r2) in arcs do
              if xl == xi && xk != xj then
                queue := (xk, xi, r2) :: queue
    return some dom

-- 379. グラフ彩色（バックトラッキング CSP ソルバ: k色彩色解探索）
def k379_graphColoringCSP (nColors : Nat) (nNodes : Nat)
    (edges : List (Nat × Nat)) : Option (Array Nat) :=
  let isSafe (colors : Array Nat) (node c : Nat) : Bool :=
    edges.all fun (u, v) =>
      if u == node && v < node then colors[v]! != c
      else if v == node && u < node then colors[u]! != c
      else true
  let rec backtrack (node : Nat) (colors : Array Nat) : Option (Array Nat) :=
    if node ≥ nNodes then some colors
    else
      let rec tryColor (c : Nat) : Option (Array Nat) :=
        if c ≥ nColors then none
        else if isSafe colors node c then
          match backtrack (node + 1) (colors.set! node c) with
          | some res => some res
          | none => tryColor (c + 1)
        else tryColor (c + 1)
      tryColor 0
  backtrack 0 (Array.replicate nNodes 0)

-- Specification theorems (added refinement).
theorem thm361_firFilter_empty_coeffs (signal : Array Int) : k361_firFilter #[] signal = #[] := rfl
theorem thm361_iirFilter_empty_signal (scale : Int) (b a : Array Int) : k362_iirFilter scale b a #[] = #[] := rfl
theorem thm361_medianFilter_zero_window (signal : Array Int) : k363_medianFilter1D 0 signal = #[] := rfl
theorem thm361_zeroCrossingCount_short (signal : Array Int) (h : signal.size < 2) : k364_zeroCrossingCount signal = 0 := by simp [k364_zeroCrossingCount, h]
theorem thm361_zeroCrossingCount_example : k364_zeroCrossingCount #[1, -1, 1] = 2 := rfl
-- 380. 整数線形不等式系（Ax ≤ b）の解検証カーネル
def k380_verifyLinearInequalities (a : Array (Array Int)) (b x : Array Int) : Bool :=
  let m := min a.size b.size
  Id.run do
    for i in [0:m] do
      let row := a[i]!
      let n := min row.size x.size
      let mut dot : Int := 0
      for j in [0:n] do
        dot := dot + row[j]! * x[j]!
      if dot > b[i]! then
        return false
    return true
