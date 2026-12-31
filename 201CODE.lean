-- 64bit 整数格子上の離散複素数（201〜206共通）
structure C64 where
  re : Int64
  im : Int64
  deriving BEq, Inhabited

-- 201. 64bit 離散複素数の加算
def k201_c64Add (z w : C64) : C64 :=
  ⟨z.re + w.re, z.im + w.im⟩

-- 202. 64bit 離散複素数の減算
def k202_c64Sub (z w : C64) : C64 :=
  ⟨z.re - w.re, z.im - w.im⟩

-- 203. 64bit 離散複素数の乗算
def k203_c64Mul (z w : C64) : C64 :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

-- 204. 64bit 離散複素数の共役
def k204_c64Conj (z : C64) : C64 :=
  ⟨z.re, -z.im⟩

-- 205. 64bit 離散複素数のスカラー倍
def k205_c64Scale (s : Int64) (z : C64) : C64 :=
  ⟨s * z.re, s * z.im⟩

-- 206. 64bit 離散複素数ベクトルのエルミート内積実部・虚部和
def k206_c64DotAcc (xs ys : Array C64) : C64 :=
  let n := min xs.size ys.size
  let rec go (i : Nat) (acc : C64) : C64 :=
    if h : i < n then
      let conjY := k204_c64Conj ys[i]!
      let prod := k203_c64Mul xs[i]! conjY
      go (i + 1) (k201_c64Add acc prod)
    else acc
  termination_by n - i
  go 0 ⟨0, 0⟩

-- 固定小数点（スケール係数 S = 10^6 相当の Int 表現, 207〜210共通）
def k207_fxMul (scale x y : Int) : Int :=
  (x * y) / scale

def k208_fxDiv (scale x y : Int) : Int :=
  if y == 0 then 0 else (x * scale) / y

def k209_fxLerp (scale a b t : Int) : Int :=
  a + ((b - a) * t) / scale

def k210_fxClip (lo hi x : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

-- 211. 行列の加算（A + B）
def k211_matAdd (a b : Array (Array Int)) : Array (Array Int) :=
  let rows := min a.size b.size
  Array.ofFn (n := rows) fun i =>
    let rA := a[i.val]!
    let rB := b[i.val]!
    let cols := min rA.size rB.size
    Array.ofFn (n := cols) fun j => rA[j.val]! + rB[j.val]!

-- 212. 行列の減算（A - B）
def k212_matSub (a b : Array (Array Int)) : Array (Array Int) :=
  let rows := min a.size b.size
  Array.ofFn (n := rows) fun i =>
    let rA := a[i.val]!
    let rB := b[i.val]!
    let cols := min rA.size rB.size
    Array.ofFn (n := cols) fun j => rA[j.val]! - rB[j.val]!

-- 213. 行列のスカラー倍（c * A）
def k213_matScale (c : Int) (a : Array (Array Int)) : Array (Array Int) :=
  a.map (fun row => row.map (fun v => c * v))

-- 214. 2x2 行列の行列式（ad - bc）
def k214_det2x2 (a b c d : Int) : Int :=
  a * d - b * c

-- 215. 3x3 行列の行列式（サラス展開）
def k215_det3x3 (m : Array (Array Int)) : Int :=
  if m.size < 3 || m[0]!.size < 3 || m[1]!.size < 3 || m[2]!.size < 3 then 0
  else
    let a := m[0]![0]!; let b := m[0]![1]!; let c := m[0]![2]!
    let d := m[1]![0]!; let e := m[1]![1]!; let f := m[1]![2]!
    let g := m[2]![0]!; let h := m[2]![1]!; let k := m[2]![2]!
    a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)

-- 216. 2次元畳み込み（Valid モード, 整数カーネル）
def k216_conv2D (img ker : Array (Array Int)) : Array (Array Int) :=
  let ih := img.size
  let kh := ker.size
  if ih == 0 || kh == 0 || ih < kh then #[]
  else
    let iw := img[0]!.size
    let kw := ker[0]!.size
    if iw == 0 || kw == 0 || iw < kw then #[]
    else
      let oh := ih - kh + 1
      let ow := iw - kw + 1
      Array.ofFn (n := oh) fun r =>
        Array.ofFn (n := ow) fun c =>
          Id.run do
            let mut acc : Int := 0
            for dr in [0:kh] do
              for dc in [0:kw] do
                acc := acc + img[r.val + dr]![c.val + dc]! * ker[dr]![dc]!
            return acc

-- 217. 2次元マックスプーリング（ストライド・カーネル幅 k）
def k217_maxPool2D (img : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  let h := img.size
  if k == 0 || h < k then #[]
  else
    let w := img[0]!.size
    if w < k then #[]
    else
      let oh := h / k
      let ow := w / k
      Array.ofFn (n := oh) fun r =>
        Array.ofFn (n := ow) fun c =>
          Id.run do
            let mut best := img[r.val * k]![c.val * k]!
            for dr in [0:k] do
              for dc in [0:k] do
                let v := img[r.val * k + dr]![c.val * k + dc]!
                if v > best then best := v
            return best

-- 218. 2次元平均プーリング（整数除算, ストライド・カーネル幅 k）
def k218_avgPool2D (img : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  let h := img.size
  if k == 0 || h < k then #[]
  else
    let w := img[0]!.size
    if w < k then #[]
    else
      let oh := h / k
      let ow := w / k
      let denom : Int := Int.ofNat (k * k)
      Array.ofFn (n := oh) fun r =>
        Array.ofFn (n := ow) fun c =>
          Id.run do
            let mut sum : Int := 0
            for dr in [0:k] do
              for dc in [0:k] do
                sum := sum + img[r.val * k + dr]![c.val * k + dc]!
            return sum / denom

-- 219. 1次元ソーベル勾配フィルタ（中心差分 [ -1, 0, 1 ]）
def k219_grad1D (xs : Array Int) : Array Int :=
  if xs.size < 3 then #[]
  else
    Array.ofFn (n := xs.size - 2) fun i =>
      xs[i.val + 2]! - xs[i.val]!

-- Specification theorems (added refinement).
theorem thm201_c64Add_comm (z w : C64) : k201_c64Add z w = k201_c64Add w z := by cases z; cases w; simp [k201_c64Add, Int64.add_comm]
theorem thm201_c64Add_zero (z : C64) : k201_c64Add z ⟨0, 0⟩ = z := by cases z; simp [k201_c64Add]
theorem thm201_c64Mul_one (z : C64) : k203_c64Mul z ⟨1, 0⟩ = z := by cases z; simp [k203_c64Mul]
theorem thm201_c64Conj_conj (z : C64) : k204_c64Conj (k204_c64Conj z) = z := by cases z; simp [k204_c64Conj]
theorem thm201_fxDiv_zero_den (scale x : Int) : k208_fxDiv scale x 0 = 0 := rfl
theorem thm201_fxLerp_zero (scale a b : Int) : k209_fxLerp scale a b 0 = a := by simp [k209_fxLerp]
-- 220. 配列要素のラグ付き自己相関（ラグ lag）
def k220_autocorrLag (xs : Array Int) (lag : Nat) : Int :=
  if lag >= xs.size then 0
  else
    let n := xs.size - lag
    let rec go (i : Nat) (acc : Int) : Int :=
      if h : i < n then
        go (i + 1) (acc + xs[i]! * xs[i + lag]!)
      else acc
    termination_by n - i
    go 0 0
