-- License Apache-2.0 Takeo Yamamoto
-- 301. ベクトル内積（整数配列ドット積）
def k301_dotInt (a b : Array Int) : Int :=
  let n := min a.size b.size
  Id.run do
    let mut acc : Int := 0
    for i in [0:n] do
      acc := acc + a[i]! * b[i]!
    return acc

-- 302. ベクトル外積（3次元整数ベクトル a × b）
def k302_cross3D (a b : Array Int) : Array Int :=
  if a.size < 3 || b.size < 3 then #[0, 0, 0]
  else
    #[ a[1]! * b[2]! - a[2]! * b[1]!
     , a[2]! * b[0]! - a[0]! * b[2]!
     , a[0]! * b[1]! - a[1]! * b[0]! ]

-- 303. テンソル積（2ベクトルの外積行列 u ⊗ v）
def k303_outerProduct (u v : Array Int) : Array (Array Int) :=
  Array.ofFn (n := u.size) fun i =>
    Array.ofFn (n := v.size) fun j =>
      u[i.val]! * v[j.val]!

-- 304. 行列の転置（Transpose）
def k304_transpose (m : Array (Array Int)) : Array (Array Int) :=
  if m.size == 0 then #[]
  else
    let rows := m.size
    let cols := m[0]!.size
    Array.ofFn (n := cols) fun j =>
      Array.ofFn (n := rows) fun i =>
        m[i.val]![j.val]!

-- 305. 正方行列の対角和（Trace）
def k305_trace (m : Array (Array Int)) : Int :=
  Id.run do
    let mut tr : Int := 0
    for i in [0:m.size] do
      if i < m[i]!.size then
        tr := tr + m[i]![i]!
    return tr

-- 306. 単位行列生成（n × n Identity Matrix）
def k306_eye (n : Nat) : Array (Array Int) :=
  Array.ofFn (n := n) fun i =>
    Array.ofFn (n := n) fun j =>
      if i.val == j.val then 1 else 0

-- 307. 対角行列生成（ベクトルから正方行列へ）
def k307_diagMat (d : Array Int) : Array (Array Int) :=
  let n := d.size
  Array.ofFn (n := n) fun i =>
    Array.ofFn (n := n) fun j =>
      if i.val == j.val then d[i.val]! else 0

-- 308. 行列乗算（A × B）
def k308_matMul (a b : Array (Array Int)) : Array (Array Int) :=
  if a.size == 0 || b.size == 0 then #[]
  else
    let m := a.size
    let k := min a[0]!.size b.size
    let n := b[0]!.size
    Array.ofFn (n := m) fun i =>
      Array.ofFn (n := n) fun j =>
        Id.run do
          let mut sum : Int := 0
          for p in [0:k] do
            sum := sum + a[i.val]![p]! * b[p]![j.val]!
          return sum

-- 309. 行列ベクトル積（A * x）
def k309_matVecMul (a : Array (Array Int)) (x : Array Int) : Array Int :=
  Array.ofFn (n := a.size) fun i =>
    k301_dotInt a[i.val]! x

-- 310. マンハッタン距離（L1 距離）
def k310_l1Dist (a b : Array Int) : Nat :=
  let n := min a.size b.size
  Id.run do
    let mut acc : Nat := 0
    for i in [0:n] do
      acc := acc + (a[i]! - b[i]!).natAbs
    return acc

-- 311. ユークリッド距離の2乗（Squared L2 距離）
def k311_l2DistSq (a b : Array Int) : Int :=
  let n := min a.size b.size
  Id.run do
    let mut acc : Int := 0
    for i in [0:n] do
      let d := a[i]! - b[i]!
      acc := acc + d * d
    return acc

-- 312. チェビシェフ距離（L∞ 距離）
def k312_linfDist (a b : Array Int) : Nat :=
  let n := min a.size b.size
  Id.run do
    let mut best : Nat := 0
    for i in [0:n] do
      let d := (a[i]! - b[i]!).natAbs
      if d > best then best := d
    return best

-- 313. ハミング距離（整数配列の不一致要素数）
def k313_hammingDist {α : Type} [BEq α] [Inhabited α] (a b : Array α) : Nat :=
  let n := min a.size b.size
  Id.run do
    let mut diff : Nat := (a.size - n) + (b.size - n)
    for i in [0:n] do
      if a[i]! != b[i]! then diff := diff + 1
    return diff

-- 314. コサイン類似度の分子と分母2乗ペア（整数厳密演算: (a·b, ||a||^2 * ||b||^2)）
def k314_cosineRationalSq (a b : Array Int) : Int × Int :=
  let dot := k301_dotInt a b
  let na := k301_dotInt a a
  let nb := k301_dotInt b b
  (dot, na * nb)

-- 315. フロベニウスノルムの2乗（行列全要素の2乗和）
def k315_frobeniusSq (m : Array (Array Int)) : Int :=
  Id.run do
    let mut acc : Int := 0
    for row in m do
      for v in row do
        acc := acc + v * v
    return acc

-- 316. 行列の L1 ノルム（列絶対値和の最大値）
def k316_matNorm1 (m : Array (Array Int)) : Nat :=
  if m.size == 0 then 0
  else
    let cols := m[0]!.size
    Id.run do
      let mut best : Nat := 0
      for j in [0:cols] do
        let mut colSum : Nat := 0
        for i in [0:m.size] do
          if j < m[i]!.size then
            colSum := colSum + m[i]![j]!.natAbs
        if colSum > best then best := colSum
      return best

-- 317. 行列の L∞ ノルム（行絶対値和の最大値）
def k317_matNormInf (m : Array (Array Int)) : Nat :=
  Id.run do
    let mut best : Nat := 0
    for row in m do
      let mut rowSum : Nat := 0
      for v in row do
        rowSum := rowSum + v.natAbs
      if rowSum > best then best := rowSum
    return best

-- 318. 上三角行列抽出（対角成分以下を 0 にマスク）
def k318_upperTriangular (m : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn (n := m.size) fun i =>
    let row := m[i.val]!
    Array.ofFn (n := row.size) fun j =>
      if i.val ≤ j.val then row[j.val]! else 0

-- 319. 下三角行列抽出（対角成分より上を 0 にマスク）
def k319_lowerTriangular (m : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn (n := m.size) fun i =>
    let row := m[i.val]!
    Array.ofFn (n := row.size) fun j =>
      if j.val ≤ i.val then row[j.val]! else 0

-- Specification theorems (added refinement).
theorem thm301_dotInt_example : k301_dotInt #[1, 2, 3] #[4, 5, 6] = 32 := rfl
theorem thm301_cross3D_example : k302_cross3D #[1, 0, 0] #[0, 1, 0] = #[0, 0, 1] := rfl
theorem thm301_cross3D_short : k302_cross3D #[1, 2] #[3, 4, 5] = #[0, 0, 0] := rfl
theorem thm301_transpose_empty : k304_transpose #[] = #[] := rfl
theorem thm301_trace_example : k305_trace #[#[1, 2], #[3, 4]] = 5 := rfl
theorem thm301_eye_zero : k306_eye 0 = #[] := rfl
-- 320. アダマール積（要素ごとの行列積 A ⊙ B）
def k320_hadamardMat (a b : Array (Array Int)) : Array (Array Int) :=
  let rows := min a.size b.size
  Array.ofFn (n := rows) fun i =>
    let rA := a[i.val]!
    let rB := b[i.val]!
    let cols := min rA.size rB.size
    Array.ofFn (n := cols) fun j =>
      rA[j.val]! * rB[j.val]!
