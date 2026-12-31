-- License Apache-2.0  Takeo Yamamoto
-- 拡張ユークリッド互除法（モジュラ逆元・中国剰余定理の基盤）
def egcdInt (a b : Int) : Int × Int × Int :=
  let rec go (r0 r1 s0 s1 t0 t1 : Int) (fuel : Nat) : Int × Int × Int :=
    match fuel with
    | 0 => (r0, s0, t0)
    | f + 1 =>
      if r1 == 0 then (r0, s0, t0)
      else
        let q := r0 / r1
        go r1 (r0 - q * r1) s1 (s0 - q * s1) t1 (t0 - q * t1) f
  go a b 1 0 0 1 256

-- 421. 素数体 F_p の正規化と加算（(a + b) mod p）
def k421_fpAdd (p a b : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) + (b % p)) % p

-- 422. 素数体 F_p の減算（(a - b) mod p）
def k422_fpSub (p a b : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) + p - (b % p)) % p

-- 423. 素数体 F_p の乗算（(a * b) mod p）
def k423_fpMul (p a b : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) * (b % p)) % p

-- 424. 素数体 F_p の繰り返し二乗法によるべき乗（a^e mod p）
def k424_fpPow (p a e : Nat) : Nat :=
  if p == 0 then 0
  else
    let rec go (base exp acc fuel : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | f + 1 =>
        if exp == 0 then acc
        else
          let acc' := if exp % 2 == 1 then (acc * base) % p else acc
          go ((base * base) % p) (exp / 2) acc' f
    go (a % p) e (1 % p) 128

-- 425. 拡張ユークリッド互除法によるモジュラ逆元（a⁻¹ mod m）
def k425_modInv (m a : Nat) : Option Nat :=
  if m ≤ 1 then none
  else
    let (g, x, _) := egcdInt (Int.ofNat (a % m)) (Int.ofNat m)
    if g != 1 then none
    else
      let mInt := Int.ofNat m
      let res := ((x % mInt) + mInt) % mInt
      some res.natAbs

-- 426. 素数体 F_p の除算（a * b⁻¹ mod p）
def k426_fpDiv (p a b : Nat) : Option Nat :=
  (k425_modInv p b).map (fun invB => k423_fpMul p a invB)

-- 427. 拡大体 F_{p^2} = F_p[i] / (i^2 + 1) の乗算カーネル
structure Fp2 where
  c0 : Nat
  c1 : Nat
  deriving BEq, DecidableEq, Repr

def k427_fp2Mul (p : Nat) (x y : Fp2) : Fp2 :=
  let a0 := k423_fpMul p x.c0 y.c0
  let a1 := k423_fpMul p x.c1 y.c1
  let c0 := k422_fpSub p a0 a1
  let b0 := k423_fpMul p x.c0 y.c1
  let b1 := k423_fpMul p x.c1 y.c0
  let c1 := k421_fpAdd p b0 b1
  ⟨c0, c1⟩

-- 428. 拡大体 F_{p^2} のフロベニウス自己同型写像（x ↦ x^p）
def k428_fp2Frobenius (p : Nat) (x : Fp2) : Fp2 :=
  ⟨k424_fpPow p x.c0 p, k422_fpSub p 0 (k424_fpPow p x.c1 p)⟩

-- 429. 拡大体 F_{p^2} のノルム（N(c0 + c1*i) = c0^2 + c1^2 mod p）
def k429_fp2Norm (p : Nat) (x : Fp2) : Nat :=
  k421_fpAdd p (k423_fpMul p x.c0 x.c0) (k423_fpMul p x.c1 x.c1)

-- 430. ルジャンドル記号（平方剰余判定 (a / p) ∈ {-1, 0, 1}）
def k430_legendreSymbol (p a : Nat) : Int :=
  if p ≤ 2 then 0
  else
    let r := a % p
    if r == 0 then 0
    else
      let e := k424_fpPow p r ((p - 1) / 2)
      if e == 1 then 1 else -1

-- 431. トネリ・シャンクス法（Tonelli-Shanks）による素数体 F_p 上の平方根探索
def k431_fpSqrt (p n : Nat) : Option Nat :=
  if p ≤ 2 then some (n % p)
  else
    let a := n % p
    if a == 0 then some 0
    else if k430_legendreSymbol p a != 1 then none
    else if p % 4 == 3 then
      some (k424_fpPow p a ((p + 1) / 4))
    else Id.run do
      let mut q := p - 1
      let mut s := 0
      while q % 2 == 0 do
        q := q / 2
        s := s + 1
      let mut z := 2
      while k430_legendreSymbol p z != -1 && z < p do
        z := z + 1
      let mut m := s
      let mut c := k424_fpPow p z q
      let mut t := k424_fpPow p a q
      let mut r := k424_fpPow p a ((q + 1) / 2)
      let mut fuel := s + 4
      while fuel > 0 && t != 0 && t != 1 do
        fuel := fuel - 1
        let mut i := 1
        let mut temp := k423_fpMul p t t
        while i < m && temp != 1 do
          temp := k423_fpMul p temp temp
          i := i + 1
        let b := k424_fpPow p c (1 <<< (m - i - 1))
        m := i
        c := k423_fpMul p b b
        t := k423_fpMul p t c
        r := k423_fpMul p r b
      if t == 1 then return some r else return none

-- 432. 中国剰余定理（CRT: 連立合同式 x ≡ r_i (mod m_i) の統合解）
def k432_crtSolve (congruences : List (Nat × Nat)) : Option (Nat × Nat) :=
  congruences.foldlM (fun (r1, m1) (r2, m2) =>
    if m1 == 0 || m2 == 0 then none
    else
      let g := Nat.gcd m1 m2
      let a1 := r1 % m1
      let a2 := r2 % m2
      if a1 % g != a2 % g then none
      else
        let m1' := m1 / g
        let m2' := m2 / g
        let diff : Int := (Int.ofNat a2 - Int.ofNat a1) / Int.ofNat g
        match k425_modInv m2' (m1' % m2') with
        | none => none
        | some inv =>
          let m2Int := Int.ofNat m2'
          let k := (((diff * Int.ofNat inv) % m2Int) + m2Int) % m2Int
          let lcmM := m1' * m2
          let ans := (a1 + m1 * k.natAbs) % lcmM
          some (ans, lcmM)
  ) (0, 1)

-- 433. 有限体 F_p 上の多項式加算
def k433_fpPolyAdd (p : Nat) (a b : Array Nat) : Array Nat :=
  let n := max a.size b.size
  Array.ofFn (n := n) fun i =>
    let va := if i.val < a.size then a[i.val]! else 0
    let vb := if i.val < b.size then b[i.val]! else 0
    k421_fpAdd p va vb

-- 434. 有限体 F_p 上の多項式乗算（畳み込み mod p）
def k434_fpPolyMul (p : Nat) (a b : Array Nat) : Array Nat :=
  if a.size == 0 || b.size == 0 || p == 0 then #[]
  else Id.run do
    let mut res := Array.replicate (a.size + b.size - 1) 0
    for i in [0:a.size] do
      for j in [0:b.size] do
        let prod := k423_fpMul p a[i]! b[j]!
        res := res.set! (i + j) (k421_fpAdd p res[i + j]! prod)
    return res

-- 435. 有限体 F_p 上の多項式剰余算（A(x) mod B(x) over F_p）
def k435_fpPolyMod (p : Nat) (a b : Array Nat) : Array Nat :=
  let trim (poly : Array Nat) : Array Nat :=
    Id.run do
      let mut endIdx := poly.size
      while endIdx > 0 && (poly[endIdx - 1]! % p) == 0 do
        endIdx := endIdx - 1
      return Array.ofFn (n := endIdx) fun i => poly[i.val]! % p
  if p == 0 then #[]
  else
    let divisor := trim b
    if divisor.size == 0 then #[]
    else Id.run do
      let mut rem := trim a
      let degB := divisor.size - 1
      let leadB := divisor[degB]!
      match k425_modInv p leadB with
      | none => return rem
      | some invLeadB =>
        let mut fuel := rem.size + 4
        while fuel > 0 && rem.size ≥ divisor.size do
          fuel := fuel - 1
          let degR := rem.size - 1
          let shift := degR - degB
          let factor := k423_fpMul p rem[degR]! invLeadB
          for j in [0:divisor.size] do
            let subVal := k423_fpMul p factor divisor[j]!
            rem := rem.set! (j + shift) (k422_fpSub p rem[j + shift]! subVal)
          rem := trim rem
        return rem

-- 436. 二面体群 D_n（正n角形の対称群: 回転 r^k と鏡映 s * r^k）の群演算
structure DihedralElem where
  rot : Nat      -- 0 .. n-1
  reflect : Bool -- false: r^rot, true: s * r^rot
  deriving BEq, DecidableEq, Repr

def k436_dihedralMul (n : Nat) (g1 g2 : DihedralElem) : DihedralElem :=
  if n == 0 then ⟨0, false⟩
  else
    match g1.reflect, g2.reflect with
    | false, false => ⟨(g1.rot + g2.rot) % n, false⟩
    | false, true  => ⟨(g1.rot + g2.rot) % n, true⟩
    | true,  false => ⟨(g1.rot + n - (g2.rot % n)) % n, true⟩
    | true,  true  => ⟨(g1.rot + n - (g2.rot % n)) % n, false⟩

-- 437. 群作用による軌道（Orbit G · x）の計算カーネル
def k437_groupOrbit {G X : Type} [BEq X] (gens : List G) (act : G → X → X) (x0 : X) : List X :=
  let rec bfs (queue visited : List X) (fuel : Nat) : List X :=
    match fuel, queue with
    | 0, _ | _, [] => visited.reverse
    | f + 1, cur :: rest =>
      let nexts := gens.filterMap fun g =>
        let y := act g cur
        if visited.contains y || rest.contains y then none else some y
      let newVisited := nexts.foldl (fun acc y => if acc.contains y then acc else y :: acc) visited
      bfs (rest ++ nexts) newVisited f
  bfs [x0] [x0] 512

-- 438. 固定点集合（Fix(g) = {x ∈ X | g · x = x}）のサイズ計算
def k438_fixedPointCount {G X : Type} [BEq X] (act : G → X → X) (g : G) (domain : List X) : Nat :=
  domain.foldl (fun acc x => if act g x == x then acc + 1 else acc) 0

-- 439. バーンサイドの補題（Burnside's Lemma）による軌道数の厳密カウント
def k439_burnsideOrbitCount {G X : Type} [BEq X] (groupElems : List G)
    (act : G → X → X) (domain : List X) : Nat :=
  if groupElems.isEmpty then 0
  else
    let totalFixed := groupElems.foldl (fun acc g => acc + k438_fixedPointCount act g domain) 0
    totalFixed / groupElems.length

-- Specification theorems (added refinement).
theorem thm421_fpAdd_zero_modulus (a b : Nat) : k421_fpAdd 0 a b = 0 := rfl
theorem thm421_fpAdd_comm (p a b : Nat) : k421_fpAdd p a b = k421_fpAdd p b a := by unfold k421_fpAdd; split <;> simp [Nat.add_comm]
theorem thm421_fpMul_comm (p a b : Nat) : k423_fpMul p a b = k423_fpMul p b a := by unfold k423_fpMul; split <;> simp [Nat.mul_comm]
theorem thm421_fpAdd_lt (p a b : Nat) (hp : 0 < p) : k421_fpAdd p a b < p := by unfold k421_fpAdd; split <;> simp_all [Nat.mod_lt]
theorem thm421_modInv_small_modulus (m a : Nat) (h : m ≤ 1) : k425_modInv m a = none := by simp [k425_modInv, h]
theorem thm421_modInv_example : k425_modInv 7 3 = some 5 := rfl
-- 440. 乗積表（ケイリー表: Cayley Table）からの結合律・単位元・逆元検証カーネル
def k440_verifyFiniteGroup (table : Array (Array Nat)) : Bool :=
  let n := table.size
  if n == 0 then false
  else Id.run do
    for i in [0:n] do
      if table[i]!.size != n then return false
      for j in [0:n] do
        if table[i]![j]! ≥ n then return false
    -- 結合律の検証: (i * j) * k == i * (j * k)
    for i in [0:n] do
      for j in [0:n] do
        let ij := table[i]![j]!
        for k in [0:n] do
          let jk := table[j]![k]!
          if table[ij]![k]! != table[i]![jk]! then
            return false
    -- 単位元 e の探索と各元の逆元存在確認
    let mut identity : Option Nat := none
    for e in [0:n] do
      let mut isId := true
      for x in [0:n] do
        if table[e]![x]! != x || table[x]![e]! != x then
          isId := false
      if isId then identity := some e
    match identity with
    | none => return false
    | some e =>
      for x in [0:n] do
        let mut hasInv := false
        for y in [0:n] do
          if table[x]![y]! == e && table[y]![x]! == e then
            hasInv := true
        if !hasInv then return false
      return true
