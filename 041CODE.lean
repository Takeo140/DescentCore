-- License Apache-2.0  Takeo Yamamoto
-- 041. ベクトル内積（Dot Product）
def k041.dotProduct (xs ys : Array Int) : Int :=
  let n := min xs.size ys.size
  (List.range n).foldl (fun acc i => acc + xs.getD i 0 * ys.getD i 0) 0

-- 042. マンハッタン距離（L1ノルム差）
def k042_l1Distance (xs ys : Array Int) : Nat :=
  let n := min xs.size ys.size
  let rec go (i acc : Nat) : Nat :=
    if h : i < n then
      go (i + 1) (acc + (xs[i]! - ys[i]!).natAbs)
    else acc
  termination_by n - i
  go 0 0

-- 043. ユークリッドノルムの2乗（L2^2）
def k043.normSq (xs : Array Int) : Int :=
  k041.dotProduct xs xs

-- 044. ベクトルスカラー倍
def k044_vecScale (c : Int) (xs : Array Int) : Array Int :=
  xs.map (fun x => c * x)

-- 045. ベクトル加算
def k045_vecAdd (xs ys : Array Int) : Array Int :=
  let n := min xs.size ys.size
  Array.ofFn (n := n) (fun i => xs[i.val]! + ys[i.val]!)

-- 行列表現（2次元配列: Array (Array Int)）
abbrev Mat := Array (Array Int)

-- 046. 行列の転置（Transpose）
def k046_transpose (m : Mat) : Mat :=
  if m.size == 0 then #[]
  else
    let rows := m.size
    let cols := m[0]!.size
    Array.ofFn (n := cols) fun j =>
      Array.ofFn (n := rows) fun i =>
        m[i.val]![j.val]!

-- 047. 行列のトレース（対角和）
def k047_trace (m : Mat) : Int :=
  let n := m.size
  let rec go (i : Nat) (acc : Int) : Int :=
    if h : i < n then
      let row := m[i]!
      let diag := if i < row.size then row[i]! else 0
      go (i + 1) (acc + diag)
    else acc
  termination_by n - i
  go 0 0

-- 048. 行列・ベクトル積（M * v）
def k048_matVecMul (m : Mat) (v : Array Int) : Array Int :=
  m.map (fun row => k041.dotProduct row v)

-- 049. 行列積（A * B）
def k049_matMul (a b : Mat) : Mat :=
  let bt := k046_transpose b
  a.map fun rowA =>
    bt.map fun colB =>
      k041.dotProduct rowA colB

-- 050. 1次元離散畳み込み（Valid Convolution）
def k050_conv1D (signal kernel : Array Int) : Array Int :=
  if signal.size < kernel.size || kernel.size == 0 then #[]
  else
    let outLen := signal.size - kernel.size + 1
    Array.ofFn (n := outLen) fun i =>
      let rec dotK (k : Nat) (acc : Int) : Int :=
        if h : k < kernel.size then
          dotK (k + 1) (acc + signal[i.val + k]! * kernel[k]!)
        else acc
      termination_by kernel.size - k
      dotK 0 0

-- 051. 1次元3点平均ステンシル更新
def k051_stencil1D (a : Array Float) : Array Float :=
  if a.size < 3 then a
  else Id.run do
    let mut out := a
    for i in [1:a.size - 1] do
      let v := (a[i - 1]! + a[i]! + a[i + 1]!) / 3.0
      out := out.setIfInBounds i v
    return out

-- 052. 台形則による数値積分
def k052_trapezoidal (f : Float → Float) (a b : Float) (n : Nat) : Float :=
  if n == 0 then 0.0
  else Id.run do
    let h := (b - a) / n.toFloat
    let mut sum := 0.5 * (f a + f b)
    for i in [1:n] do
      sum := sum + f (a + i.toFloat * h)
    return sum * h

-- 053. 二分法による求根（Bisection Method）
def k053_bisection (f : Float → Float) (lo hi : Float) (iters : Nat) : Float :=
  let rec go (a b : Float) (rem : Nat) : Float :=
    let mid := 0.5 * (a + b)
    match rem with
    | 0 => mid
    | k + 1 =>
      if f a * f mid <= 0.0 then go a mid k else go mid b k
  go lo hi iters

-- 054. 1次元ニュートン法による求根
def k054_newton1D (f df : Float → Float) (x0 : Float) (iters : Nat) : Float :=
  let rec go (x : Float) (rem : Nat) : Float :=
    match rem with
    | 0 => x
    | k + 1 =>
      let d := df x
      if d == 0.0 then x else go (x - f x / d) k
  go x0 iters

-- 055. 陽的オイラー法（常微分方程式 y' = f(t, y) の1ステップ系列）
def k055_eulerODE (f : Float → Float → Float) (t0 y0 dt : Float) (steps : Nat) : Array Float :=
  Id.run do
    let mut t := t0
    let mut y := y0
    let mut traj := #[y0]
    for _ in [0:steps] do
      y := y + dt * f t y
      t := t + dt
      traj := traj.push y
    return traj

-- 056. 最大部分配列和（カダネのアルゴリズム）
def k056_kadane (xs : Array Int) : Int :=
  if xs.size == 0 then 0
  else Id.run do
    let mut best := xs[0]!
    let mut cur := xs[0]!
    for i in [1:xs.size] do
      let v := xs[i]!
      cur := max v (cur + v)
      best := max best cur
    return best

-- 057. コイン両替問題（最小枚数 DP）
def k057_coinChange (coins : List Nat) (amount : Nat) : Option Nat :=
  Id.run do
    let inf := amount + 1
    let mut dp := Array.replicate (amount + 1) inf
    dp := dp.setIfInBounds 0 0
    for a in [1:amount + 1] do
      for c in coins do
        if c <= a then
          let prev := dp[a - c]!
          if prev + 1 < dp[a]! then
            dp := dp.setIfInBounds a (prev + 1)
    let ans := dp[amount]!
    return if ans >= inf then none else some ans

-- 058. 0-1 ナップサック問題（最大価値 DP）
def k058_knapsack01 (items : List (Nat × Nat)) (cap : Nat) : Nat :=
  Id.run do
    let mut dp := Array.replicate (cap + 1) 0
    for (w, v) in items do
      if w <= cap then
        for cRev in [0:cap - w + 1] do
          let c := cap - cRev
          let cand := dp[c - w]! + v
          if cand > dp[c]! then
            dp := dp.setIfInBounds c cand
    return dp[cap]!

-- 059. 最長共通部分列長（LCS 長さ DP）
def k059_lcsLength {α : Type} [BEq α] [Inhabited α] (xs ys : Array α) : Nat :=
  Id.run do
    let m := ys.size
    let mut prev := Array.replicate (m + 1) 0
    for i in [0:xs.size] do
      let mut cur := Array.replicate (m + 1) 0
      for j in [0:m] do
        let val :=
          if xs[i]! == ys[j]! then prev[j]! + 1
          else max prev[j + 1]! cur[j]!
        cur := cur.setIfInBounds (j + 1) val
      prev := cur
    return prev[m]!

-- Specification theorems (added refinement).
theorem thm041_dot_nil : k041.dotProduct #[] #[] = 0 := rfl
theorem thm041_dot_example : k041.dotProduct #[1, 2, 3] #[4, 5, 6] = 32 := rfl
theorem thm041_normSq_example : k043.normSq #[3, 4] = 25 := rfl
theorem thm041_vecAdd_example : k045_vecAdd #[1, 2] #[3, 4] = #[4, 6] := by decide
theorem thm041_transpose_nil : k046_transpose #[] = #[] := by decide
-- 060. レーベンシュタイン距離（編集距離 DP）
def k060_editDistance {α : Type} [BEq α] [Inhabited α] (xs ys : Array α) : Nat :=
  Id.run do
    let m := ys.size
    let mut prev := Array.ofFn (n := m + 1) (fun j => j.val)
    for i in [0:xs.size] do
      let mut cur := Array.replicate (m + 1) 0
      cur := cur.setIfInBounds 0 (i + 1)
      for j in [0:m] do
        let cost := if xs[i]! == ys[j]! then 0 else 1
        let del := prev[j + 1]! + 1
        let ins := cur[j]! + 1
        let sub := prev[j]! + cost
        cur := cur.setIfInBounds (j + 1) (min del (min ins sub))
      prev := cur
    return prev[m]!
