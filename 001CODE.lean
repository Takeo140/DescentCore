-- License Apache-2.0  Takeo Yamamoto
-- 001. 階乗（末尾再帰）
def k001_fact (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * (k + 1))
  go n 1

-- 002. フィボナッチ数（線形時間ペア遷移）
def k002_fib (n : Nat) : Nat :=
  let rec go : Nat → Nat × Nat
    | 0 => (0, 1)
    | k + 1 =>
      let p := go k
      (p.snd, p.fst + p.snd)
  (go n).fst

-- 003. ユークリッドの互除法（GCD）
def k003_gcd (a b : Nat) : Nat :=
  if h : b = 0 then a
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    k003_gcd b (a % b)
termination_by b

-- 004. 最小公倍数（LCM）
def k004_lcm (a b : Nat) : Nat :=
  if a = 0 || b = 0 then 0 else (a / k003_gcd a b) * b

-- 005. バイナリ累乗法（高速べき乗）
def k005_pow (base exp : Nat) : Nat :=
  match exp with
  | 0 => 1
  | e + 1 =>
    let half := k005_pow base ((e + 1) / 2)
    if (e + 1) % 2 = 0 then half * half else base * half * half
termination_by exp

-- 006. モジュラ累乗（base^exp mod m）
def k006_modPow (base exp m : Nat) : Nat :=
  if m = 0 then 0
  else
    match exp with
    | 0 => 1 % m
    | e + 1 =>
      let half := k006_modPow base ((e + 1) / 2) m
      let sq := (half * half) % m
      if (e + 1) % 2 = 0 then sq else ((base % m) * sq) % m
termination_by exp

-- 007. 拡張ユークリッド互除法（g, x, y where a*x + b*y = g）
def k007_extGcd (a b : Int) : Int × Int × Int :=
  if h : b = 0 then (a, 1, 0)
  else
    let (g, x1, y1) := k007_extGcd b (a % b)
    (g, y1, x1 - (a / b) * y1)
termination_by b.natAbs
decreasing_by
  exact Int.ofNat_lt.mp (by rw [Int.cast_natAbs, Int.cast_natAbs, Int.abs_of_nonneg (Int.emod_nonneg a h)]; exact Int.emod_lt a h) |> fun _ =>
    Int.ofNat_lt.mp (by rw [Int.cast_natAbs, Int.cast_natAbs, Int.abs_of_nonneg (Int.emod_nonneg a h)]; exact Int.emod_lt a h)

-- 008. 整数平方根（ニュートン法）
def k008_isqrt (n : Nat) : Nat :=
  if n < 2 then n
  else
    let rec go (x : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => x
      | f + 1 =>
        let nx := (x + n / x) / 2
        if nx ≥ x then x else go nx f
    go (n / 2) n

-- 009. 試し割り素数判定
def k009_isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else
    let limit := k008_isqrt n
    let rec go (d : Nat) : Bool :=
      if h : d ≤ limit then
        if n % d = 0 then false else go (d + 1)
      else true
    termination_by limit + 1 - d
    go 2

-- 010. 素因数分解（昇順リスト）
def k010_primeFactors (n : Nat) : List Nat :=
  let rec go (m d fuel : Nat) : List Nat :=
    match fuel with
    | 0 => if m > 1 then [m] else []
    | f + 1 =>
      if m ≤ 1 then []
      else if d * d > m then [m]
      else if m % d = 0 then d :: go (m / d) d f
      else go m (d + 1) f
  go n 2 (n + 1)

-- 011. オイラーのトーシェント関数 φ(n)
def k011_totient (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let rec go (i acc : Nat) : Nat :=
      if h : i ≤ n then
        let acc' := if k003_gcd i n = 1 then acc + 1 else acc
        go (i + 1) acc'
      else acc
    termination_by n + 1 - i
    go 1 0

-- 012. 約数総和関数 σ(n)
def k012_divisorSum (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let rec go (i acc : Nat) : Nat :=
      if h : i ≤ n then
        let acc' := if n % i = 0 then acc + i else acc
        go (i + 1) acc'
      else acc
    termination_by n + 1 - i
    go 1 0

-- 013. 二項係数 nCk
def k013_binom (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    let rec go (i acc : Nat) : Nat :=
      if h : i < k' then
        go (i + 1) (acc * (n - i) / (i + 1))
      else acc
    termination_by k' - i
    go 0 1

-- 014. ポップカウント（64bit 整数中の 1 のビット数）
def k014_popcount64 (x : UInt64) : Nat :=
  let rec go (v : UInt64) (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | rem + 1 =>
      let bit := if (v &&& 1) == 1 then 1 else 0
      go (v >>> 1) rem (acc + bit)
  go x 64 0

-- 015. 64bit 左ローテーション（rotl64）
def k015_rotl64 (x : UInt64) (r : UInt64) : UInt64 :=
  let s := r &&& 63
  if s == 0 then x else (x <<< s) ||| (x >>> (64 - s))

-- 016. 64bit 右ローテーション（rotr64）
def k016_rotr64 (x : UInt64) (r : UInt64) : UInt64 :=
  let s := r &&& 63
  if s == 0 then x else (x >>> s) ||| (x <<< (64 - s))

-- 017. 2の冪乗切り上げ（nextPow2）
def k017_nextPow2 (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else
    let rec go (p : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => p
      | f + 1 => if p ≥ n then p else go (p * 2) f
    go 1 (n + 1)

-- 018. コラッツ軌道ステップ数
def k018_collatzSteps (n maxSteps : Nat) : Option Nat :=
  let rec go (cur steps rem : Nat) : Option Nat :=
    if cur ≤ 1 then some steps
    else match rem with
      | 0 => none
      | f + 1 =>
        let next := if cur % 2 = 0 then cur / 2 else 3 * cur + 1
        go next (steps + 1) f
  go n 0 maxSteps

-- 019. 10進数から任意基数への変換（下位桁リスト）
def k019_toBase (base n : Nat) : List Nat :=
  if base < 2 then []
  else
    let rec go (m fuel : Nat) : List Nat :=
      match fuel with
      | 0 => []
      | f + 1 =>
        if m = 0 then []
        else (m % base) :: go (m / base) f
    if n = 0 then [0] else go n (n + 1)

-- Specification theorems (added refinement).
theorem thm001_fact_five : k001_fact 5 = 120 := rfl
theorem thm001_fib_ten : k002_fib 10 = 55 := rfl
theorem thm001_gcd_zero_right (a : Nat) : k003_gcd a 0 = a := by simp [k003_gcd]
theorem thm001_lcm_zero_left (b : Nat) : k004_lcm 0 b = 0 := rfl
theorem thm001_pow_zero (b : Nat) : k005_pow b 0 = 1 := by simp [k005_pow]
theorem thm001_nextPow2_one : k017_nextPow2 1 = 1 := rfl
-- 020. ホーナー法による多項式評価（係数リスト [a0, a1, ..., an]）
def k020_hornerEval (coeffs : List Int) (x : Int) : Int :=
  coeffs.foldr (fun c acc => c + x * acc) 0
