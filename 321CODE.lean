-- License Apache-2.0  Takeo Yamamoto
-- スケール係数 S を用いた固定小数点ベースの数値最適化・力学系カーネル（321〜340共通）

-- 321. 1次元最急降下法ステップ（勾配関数 grad, 学習率 lr / scale）
def k321_gdStep1D (grad : Int → Int) (scale lr x : Int) : Int :=
  x - (lr * grad x) / scale

-- 322. 多変数ベクトル最急降下法ステップ（配列勾配ベクトル更新）
def k322_gdStepVec (gradFn : Array Int → Array Int) (scale lr : Int) (x : Array Int) : Array Int :=
  let g := gradFn x
  let n := min x.size g.size
  Array.ofFn (n := n) fun i =>
    x[i.val]! - (lr * g[i.val]!) / scale

-- 323. モメンタム法（重球法: Heavy-Ball Momentum）状態更新ステップ
def k323_momentumStep (gradFn : Array Int → Array Int) (scale beta lr : Int)
    (x v : Array Int) : Array Int × Array Int :=
  let g := gradFn x
  let n := min x.size (min v.size g.size)
  let vNext := Array.ofFn (n := n) fun i =>
    (beta * v[i.val]!) / scale - (lr * g[i.val]!) / scale
  let xNext := Array.ofFn (n := n) fun i =>
    x[i.val]! + vNext[i.val]!
  (xNext, vNext)

-- 324. ネステロフ加速勾配法（NAG）ステップ
def k324_nesterovStep (gradFn : Array Int → Array Int) (scale beta lr : Int)
    (x v : Array Int) : Array Int × Array Int :=
  let n := min x.size v.size
  let lookahead := Array.ofFn (n := n) fun i =>
    x[i.val]! + (beta * v[i.val]!) / scale
  let g := gradFn lookahead
  let vNext := Array.ofFn (n := n) fun i =>
    (beta * v[i.val]!) / scale - (lr * g[i.val]!) / scale
  let xNext := Array.ofFn (n := n) fun i =>
    x[i.val]! + vNext[i.val]!
  (xNext, vNext)

-- 325. 近接勾配法（L1 正則化 / 軟閾値作用素 Soft-Thresholding）
def k325_softThreshold (lambda x : Int) : Int :=
  if x > lambda then x - lambda
  else if x < -lambda then x + lambda
  else 0

-- 326. 射影勾配法（ボックス制約 [lo, hi] への射影付き更新）
def k326_projectedGdStep (grad : Int → Int) (scale lr lo hi x : Int) : Int :=
  let raw := x - (lr * grad x) / scale
  if raw < lo then lo else if raw > hi then hi else raw

-- 327. 黄金分割探索（単峰関数の整数区間最小値探索）
def k327_goldenSectionSearch (f : Int → Int) (lo hi : Int) (iters : Nat) : Int :=
  let rec go (a b : Int) (k : Nat) : Int :=
    match k with
    | 0 => (a + b) / 2
    | rem + 1 =>
      if b - a ≤ 2 then
        let m := (a + b) / 2
        let fa := f a; let fm := f m; let fb := f b
        if fa ≤ fm && fa ≤ fb then a
        else if fm ≤ fb then m
        else b
      else
        -- 黄金比近似 382 : 618
        let c := a + ((b - a) * 382) / 1000
        let d := a + ((b - a) * 618) / 1000
        if f c < f d then go a d rem
        else go c b rem
  go lo hi iters

-- 328. 三分探索（離散凸関数の最小点探索）
def k328_ternarySearch (f : Int → Int) (lo hi : Int) (iters : Nat) : Int :=
  let rec go (a b : Int) (k : Nat) : Int :=
    match k with
    | 0 => (a + b) / 2
    | rem + 1 =>
      if b - a < 3 then
        let m := (a + b) / 2
        if f m < f a then (if f b < f m then b else m)
        else if f b < f a then b else a
      else
        let m1 := a + (b - a) / 3
        let m2 := b - (b - a) / 3
        if f m1 < f m2 then go a m2 rem
        else go m1 b rem
  go lo hi iters

-- 329. 前進オイラー法（1階常微分方程式 dy/dt = f(t, y) 1ステップ）
def k329_eulerStep (f : Int → Int → Int) (scale dt t y : Int) : Int × Int :=
  let yNext := y + (dt * f t y) / scale
  (t + dt, yNext)

-- 330. ホイン法（Heun's Method / 改良オイラー法 2次精度ステップ）
def k330_heunStep (f : Int → Int → Int) (scale dt t y : Int) : Int × Int :=
  let k1 := f t y
  let yPred := y + (dt * k1) / scale
  let k2 := f (t + dt) yPred
  let yNext := y + (dt * (k1 + k2)) / (2 * scale)
  (t + dt, yNext)

-- 331. 4次ルンゲ＝クッタ法（RK4 固定小数点整数ステップ）
def k331_rk4Step (f : Int → Int → Int) (scale dt t y : Int) : Int × Int :=
  let halfDt := dt / 2
  let k1 := f t y
  let k2 := f (t + halfDt) (y + (halfDt * k1) / scale)
  let k3 := f (t + halfDt) (y + (halfDt * k2) / scale)
  let k4 := f (t + dt) (y + (dt * k3) / scale)
  let yNext := y + (dt * (k1 + 2 * k2 + 2 * k3 + k4)) / (6 * scale)
  (t + dt, yNext)

-- 332. 速度ベルレ法（Velocity Verlet シンプレクティック積分器: ハミルトン力学保存）
def k332_velocityVerletStep (accel : Int → Int) (scale dt x v : Int) : Int × Int :=
  let a0 := accel x
  let xNext := x + (v * dt) / scale + (a0 * dt * dt) / (2 * scale * scale)
  let a1 := accel xNext
  let vNext := v + ((a0 + a1) * dt) / (2 * scale)
  (xNext, vNext)

-- 333. リープフロッグ法（Leapfrog  symplectic integrator）
def k333_leapfrogStep (accel : Int → Int) (scale dt x vHalf : Int) : Int × Int :=
  let xNext := x + (vHalf * dt) / scale
  let aNext := accel xNext
  let vHalfNext := vHalf + (aNext * dt) / scale
  (xNext, vHalfNext)

-- 334. ロジスティック写像（カオス力学系 x_{n+1} = r * x_n * (1 - x_n)）
def k334_logisticMapStep (scale r x : Int) : Int :=
  (r * x * (scale - x)) / (scale * scale)

-- 335. ロトカ・ヴォルテラ方程式（捕食者・被食者モデル オイラー離散化ステップ）
def k335_lotkaVolterraStep (scale dt alpha beta delta gamma x y : Int) : Int × Int :=
  let dx := (alpha * x) / scale - (beta * x * y) / (scale * scale)
  let dy := (delta * x * y) / (scale * scale) - (gamma * y) / scale
  (x + (dt * dx) / scale, y + (dt * dy) / scale)

-- 336. ローレンツ方程式（3次元カオスアトラクタ オイラー離散化ステップ）
def k336_lorenzStep (scale dt sigma rho beta x y z : Int) : Int × Int × Int :=
  let dx := (sigma * (y - x)) / scale
  let dy := (x * (rho - z)) / (scale * scale) - y
  let dz := (x * y) / scale - (beta * z) / scale
  ( x + (dt * dx) / scale
  , y + (dt * dy) / scale
  , z + (dt * dz) / scale )

-- 337. 減衰調和振動子（バネ・ダンパ系 状態空間離散ステップ）
def k337_dampedOscillatorStep (scale dt kSpring cDamp x v : Int) : Int × Int :=
  let acc := -(kSpring * x + cDamp * v) / scale
  let vNext := v + (acc * dt) / scale
  let xNext := x + (vNext * dt) / scale
  (xNext, vNext)

-- 338. 1次元熱伝導方程式（陽解法 FTCS: Forward-Time Central-Space 1ステップ）
def k338_heatEquation1DStep (scale alpha : Int) (u : Array Int) : Array Int :=
  let n := u.size
  if n < 3 then u
  else
    Array.ofFn (n := n) fun i =>
      let idx := i.val
      if idx == 0 || idx == n - 1 then u[idx]!
      else
        let lap := u[idx - 1]! - 2 * u[idx]! + u[idx + 1]!
        u[idx]! + (alpha * lap) / scale

-- 339. 1次元波動方程式（陽解法 2階時間差分 1ステップ: uPrev, uCurr → uNext）
def k339_waveEquation1DStep (scale cSq : Int) (uPrev uCurr : Array Int) : Array Int :=
  let n := min uPrev.size uCurr.size
  if n < 3 then uCurr
  else
    Array.ofFn (n := n) fun i =>
      let idx := i.val
      if idx == 0 || idx == n - 1 then uCurr[idx]!
      else
        let lap := uCurr[idx - 1]! - 2 * uCurr[idx]! + uCurr[idx + 1]!
        2 * uCurr[idx]! - uPrev[idx]! + (cSq * lap) / scale

-- Specification theorems (added refinement).
theorem thm321_gdStep1D_zero_lr (grad : Int → Int) (scale x : Int) : k321_gdStep1D grad scale 0 x = x := by simp [k321_gdStep1D]
theorem thm321_gdStepVec_empty (gradFn : Array Int → Array Int) (scale lr : Int) : k322_gdStepVec gradFn scale lr #[] = #[] := rfl
theorem thm321_softThreshold_zero (lambda : Int) (hlam : 0 <= lambda) : k325_softThreshold lambda 0 = 0 := by by_cases h : (0:Int) > lambda <;> by_cases h2 : (0:Int) < -lambda <;> simp [k325_softThreshold, h, h2] <;> omega
theorem thm321_softThreshold_pos (lambda x : Int) (h : lambda < x) : k325_softThreshold lambda x = x - lambda := by simp [k325_softThreshold, h]
theorem thm321_projectedGdStep_mem (grad : Int -> Int) (scale lr lo hi x : Int) (h : lo ≤ hi) : lo ≤ k326_projectedGdStep grad scale lr lo hi x ∧ k326_projectedGdStep grad scale lr lo hi x ≤ hi := by by_cases h1 : x - (lr * grad x) / scale < lo <;> by_cases h2 : x - (lr * grad x) / scale > hi <;> simp [k326_projectedGdStep, h1, h2] <;> omega
-- 340. 1次元セルオートマトン（ウルフラム規則 rule : UInt8, 周期境界）
def k340_elementaryCA1D (rule : UInt8) (cells : Array Bool) : Array Bool :=
  let n := cells.size
  if n == 0 then #[]
  else
    Array.ofFn (n := n) fun i =>
      let idx := i.val
      let left := cells[(idx + n - 1) % n]!
      let center := cells[idx]!
      let right := cells[(idx + 1) % n]!
      let pattern : UInt8 :=
        (if left then 4 else 0) |||
        (if center then 2 else 0) |||
        (if right then 1 else 0)
      ((rule >>> pattern) &&& 1) == 1
