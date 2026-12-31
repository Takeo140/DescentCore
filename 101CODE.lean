-- License Apache-2.0  Takeo Yamamoto
-- ガウス整数構造体 z = re + im * i（101〜105共通）
structure GaussInt where
  re : Int
  im : Int
  deriving BEq

-- 101. ガウス整数の加算
def k101_gadd (z w : GaussInt) : GaussInt :=
  ⟨z.re + w.re, z.im + w.im⟩

-- 102. ガウス整数の減算
def k102_gsub (z w : GaussInt) : GaussInt :=
  ⟨z.re - w.re, z.im - w.im⟩

-- 103. ガウス整数の乗算
def k103_gmul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

-- 104. ガウス整数の共役
def k104_gconj (z : GaussInt) : GaussInt :=
  ⟨z.re, -z.im⟩

-- 105. ガウス整数のノルム（|z|^2 = re^2 + im^2）
def k105_gnormSq (z : GaussInt) : Int :=
  z.re * z.re + z.im * z.im

-- 106. モジュラ加算（(a + b) mod m）
def k106_modAdd (m a b : Nat) : Nat :=
  if m == 0 then 0 else ((a % m) + (b % m)) % m

-- 107. モジュラ乗算（(a * b) mod m）
def k107_modMul (m a b : Nat) : Nat :=
  if m == 0 then 0 else ((a % m) * (b % m)) % m

-- 108. 素数法 m におけるフェルマー小定理ベースのモジュラ逆元
def k108_modInvPrime (a m : Nat) : Nat :=
  if m ≤ 1 then 0
  else
    let rec powMod (b e : Nat) : Nat :=
      match e with
      | 0 => 1 % m
      | k + 1 =>
        let h := powMod b ((k + 1) / 2)
        let sq := (h * h) % m
        if (k + 1) % 2 = 0 then sq else ((b % m) * sq) % m
    termination_by e
    powMod (a % m) (m - 2)

-- 109. 2つの合同式 x ≡ r1 (mod m1), x ≡ r2 (mod m2) の統合ステップ
def k109_crtStep (r1 m1 r2 m2 : Int) : Option (Int × Int) :=
  if m1 <= 0 || m2 <= 0 then none
  else
    let rec go (k : Nat) (cand : Int) : Option (Int × Int) :=
      match k with
      | 0 => none
      | rem + 1 =>
        if ((cand - r2) % m2 + m2) % m2 == 0 then
          some (cand, m1 * m2)
        else
          go rem (cand + m1)
    go m2.natAbs (((r1 % m1) + m1) % m1)

-- 110. 整数配列の総和
def k110_sumArray (xs : Array Int) : Int :=
  xs.foldl (fun acc x => acc + x) 0

-- 111. 整数配列の最大値（空配列時は None）
def k111_maxArray (xs : Array Int) : Option Int :=
  if h : xs.size > 0 then
    some (xs.foldl (fun acc x => if x > acc then x else acc) xs[0])
  else none

-- 112. 整数配列の最小値（空配列時は None）
def k112_minArray (xs : Array Int) : Option Int :=
  if h : xs.size > 0 then
    some (xs.foldl (fun acc x => if x < acc then x else acc) xs[0])
  else none

-- 113. 配列要素の反転（インプレース相当の配列構築）
def k113_revArray {α : Type} [Inhabited α] (xs : Array α) : Array α :=
  let n := xs.size
  Array.ofFn (n := n) fun i => xs[n - 1 - i.val]!

-- 114. 配列要素の左回転シフト
def k114_rotLeftArray {α : Type} [Inhabited α] (xs : Array α) (k : Nat) : Array α :=
  let n := xs.size
  if n == 0 then xs
  else
    let s := k % n
    Array.ofFn (n := n) fun i => xs[(i.val + s) % n]!

-- 多項式表現：昇冪係数リスト [a0, a1, ..., ad]（115〜120共通）
abbrev Poly := List Int

-- 115. 多項式の正規化（末尾の 0 係数を除去）
def k115_polyTrim (p : Poly) : Poly :=
  (k113_revArray p.toArray).toList.dropWhile (· == 0) |> fun r => (k113_revArray r.toArray).toList

-- 116. 多項式の加算
def k116_polyAdd (p q : Poly) : Poly :=
  let rec go : Poly → Poly → Poly
    | [], ys => ys
    | xs, [] => xs
    | x :: xt, y :: yt => (x + y) :: go xt yt
  k115_polyTrim (go p q)

-- 117. 多項式の減算
def k117_polySub (p q : Poly) : Poly :=
  let rec go : Poly → Poly → Poly
    | [], ys => ys.map (fun y => -y)
    | xs, [] => xs
    | x :: xt, y :: yt => (x - y) :: go xt yt
  k115_polyTrim (go p q)

-- 118. 単項式 c * x^deg と多項式の積
def k118_polyMulTerm (c : Int) (deg : Nat) (p : Poly) : Poly :=
  if c == 0 then []
  else k115_polyTrim (List.replicate deg 0 ++ p.map (fun a => c * a))

-- 119. 多項式の乗算
def k119_polyMul (p q : Poly) : Poly :=
  let rec go (idx : Nat) : Poly → Poly
    | [] => []
    | c :: rest => k116_polyAdd (k118_polyMulTerm c idx q) (go (idx + 1) rest)
  k115_polyTrim (go 0 p)

-- Specification theorems (added refinement).
theorem thm101_gadd_comm (z w : GaussInt) : k101_gadd z w = k101_gadd w z := by cases z; cases w; simp [k101_gadd, Int.add_comm]
theorem thm101_gadd_zero (z : GaussInt) : k101_gadd z ⟨0, 0⟩ = z := by cases z; simp [k101_gadd]
theorem thm101_gmul_one (z : GaussInt) : k103_gmul z ⟨1, 0⟩ = z := by cases z; simp [k103_gmul]
theorem thm101_gconj_conj (z : GaussInt) : k104_gconj (k104_gconj z) = z := by cases z; simp [k104_gconj]
theorem thm101_gnormSq_nonneg (z : GaussInt) : 0 ≤ k105_gnormSq z := Int.add_nonneg (by cases Int.le_total 0 z.re with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h) (by cases Int.le_total 0 z.im with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h)
theorem thm101_modAdd_zero_modulus (a b : Nat) : k106_modAdd 0 a b = 0 := rfl
-- 120. 多項式の形式微分（d/dx）
def k120_polyDeriv (p : Poly) : Poly :=
  match p with
  | [] | [_] => []
  | _ :: rest =>
    let rec go (deg : Nat) : Poly → Poly
      | [] => []
      | c :: cs => (c * Int.ofNat deg) :: go (deg + 1) cs
    k115_polyTrim (go 1 rest)
