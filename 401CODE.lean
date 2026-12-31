-- License Apache-2.0  Takeo Yamamoto
-- 401. 階乗（Factorial n!）
def k401_factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * k401_factorial n

-- 402. 二項係数（パスカルの三角形・乗除反復カーネル nCr）
def k402_binomial (n r : Nat) : Nat :=
  if r > n then 0
  else
    let k := min r (n - r)
    let rec go (fuel i acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel + 1 => if i ≥ k then acc
        else go fuel (i + 1) ((acc * (n - i)) / (i + 1))
    go (k + 1) 0 1

-- 403. カタラン数（Catalan Number C_n = (2n C n) / (n + 1)）
def k403_catalan (n : Nat) : Nat :=
  k402_binomial (2 * n) n / (n + 1)

-- 404. 第1種スターリング数（符号なし: n要素をk個の巡回置換に分ける場合の数）
def k404_stirlingFirst (n k : Nat) : Nat :=
  if n == 0 && k == 0 then 1
  else if n == 0 || k == 0 || k > n then 0
  else Id.run do
    let mut dp := Array.replicate (n + 1) (Array.replicate (k + 1) 0)
    dp := dp.set! 0 (dp[0]!.set! 0 1)
    for i in [1:n + 1] do
      for j in [1:min i k + 1] do
        let val := (i - 1) * dp[i - 1]![j]! + dp[i - 1]![j - 1]!
        dp := dp.set! i (dp[i]!.set! j val)
    return dp[n]![k]!

-- 405. 第2種スターリング数（n要素をk個の空でない部分集合に分ける場合の数）
def k405_stirlingSecond (n k : Nat) : Nat :=
  if n == 0 && k == 0 then 1
  else if n == 0 || k == 0 || k > n then 0
  else Id.run do
    let mut dp := Array.replicate (n + 1) (Array.replicate (k + 1) 0)
    dp := dp.set! 0 (dp[0]!.set! 0 1)
    for i in [1:n + 1] do
      for j in [1:min i k + 1] do
        let val := j * dp[i - 1]![j]! + dp[i - 1]![j - 1]!
        dp := dp.set! i (dp[i]!.set! j val)
    return dp[n]![k]!

-- 406. ベル数（Bell Number B_n: n要素集合の分割総数）
def k406_bellNumber (n : Nat) : Nat :=
  Id.run do
    let mut total := 0
    for k in [0:n + 1] do
      total := total + k405_stirlingSecond n k
    return total

-- 407. 整数分割数（Partition Function p(n): 正整数nを正整数の和で表す通り数）
def k407_partitionCount (n : Nat) : Nat :=
  Id.run do
    let mut dp := Array.replicate (n + 1) 0
    dp := dp.set! 0 1
    for part in [1:n + 1] do
      for s in [part:n + 1] do
        dp := dp.set! s (dp[s]! + dp[s - part]!)
    return dp[n]!

-- 408. 互いに異なる整数への分割数（Distinct Partitions q(n)）
def k408_distinctPartitionCount (n : Nat) : Nat :=
  Id.run do
    let mut dp := Array.replicate (n + 1) 0
    dp := dp.set! 0 1
    for part in [1:n + 1] do
      for rev in [0:n + 1 - part] do
        let s := n - rev
        dp := dp.set! s (dp[s]! + dp[s - part]!)
    return dp[n]!

-- 409. ヤング図形（広義単調減少分割リスト）の共役分割（転置）計算
def k409_conjugatePartition (parts : List Nat) : List Nat :=
  match parts with
  | [] => []
  | maxCols :: _ =>
    (List.range maxCols).map fun c =>
      parts.foldl (fun acc rowLen => if rowLen > c then acc + 1 else acc) 0

-- 410. ヤング図形のフック長（Hook Length h(i, j)）計算
def k410_hookLength (parts : List Nat) (row col : Nat) : Nat :=
  match parts[row]? with
  | none => 0
  | some rLen =>
    if col ≥ rLen then 0
    else
      let arm := rLen - col - 1
      let leg := (parts.drop (row + 1)).foldl
        (fun acc len => if len > col then acc + 1 else acc) 0
      arm + leg + 1

-- 411. フック長公式（Hook-Length Formula）による標準ヤング盤（SYT）の総数
def k411_standardYoungTableauxCount (parts : List Nat) : Nat :=
  let n := parts.foldl (· + ·) 0
  let num := k401_factorial n
  let denom := Id.run do
    let mut prod := 1
    let mut r := 0
    for rowLen in parts do
      for c in [0:rowLen] do
        let h := k410_hookLength parts r c
        if h > 0 then prod := prod * h
      r := r + 1
    return prod
  if denom == 0 then 0 else num / denom

-- 412. 置換群 S_n の有効性検証（0..n-1 の全単射判定）
def k412_isValidPerm (p : Array Nat) : Bool :=
  let n := p.size
  Id.run do
    let mut seen := Array.replicate n false
    for v in p do
      if v ≥ n || seen[v]! then
        return false
      seen := seen.set! v true
    return true

-- 413. 置換の合成（σ ∘ τ: i ↦ σ[τ[i]]）
def k413_permCompose (sigma tau : Array Nat) : Array Nat :=
  let n := min sigma.size tau.size
  Array.ofFn (n := n) fun i =>
    let t := tau[i.val]!
    if t < sigma.size then sigma[t]! else t

-- 414. 逆置換（σ⁻¹）の構成
def k414_permInverse (sigma : Array Nat) : Array Nat :=
  let n := sigma.size
  Id.run do
    let mut inv := Array.replicate n 0
    for i in [0:n] do
      let v := sigma[i]!
      if v < n then inv := inv.set! v i
    return inv

-- 415. 置換の巡回置換分解（Cycle Decomposition）
def k415_permCycles (sigma : Array Nat) : List (List Nat) :=
  let n := sigma.size
  Id.run do
    let mut visited := Array.replicate n false
    let mut cycles : List (List Nat) := []
    for start in [0:n] do
      if !visited[start]! then
        let mut cyc : List Nat := []
        let mut cur := start
        let mut fuel := n + 1
        while fuel > 0 && !visited[cur]! do
          fuel := fuel - 1
          visited := visited.set! cur true
          cyc := cur :: cyc
          let nxt := sigma[cur]!
          if nxt < n then cur := nxt else fuel := 0
        cycles := cyc.reverse :: cycles
    return cycles.reverse

-- 416. 置換の符号（パリティ: 偶置換 = 1, 奇置換 = -1）と転倒数
def k416_permSign (sigma : Array Nat) : Int :=
  let n := sigma.size
  Id.run do
    let mut invCount : Nat := 0
    for i in [0:n] do
      for j in [i + 1:n] do
        if sigma[i]! > sigma[j]! then
          invCount := invCount + 1
    return if invCount % 2 == 0 then 1 else -1

-- 417. 置換の位数（Order: 恒等置換に戻る最小正冪、巡回長の最小公倍数）
def k417_permOrder (sigma : Array Nat) : Nat :=
  let cycles := k415_permCycles sigma
  cycles.foldl (fun acc c =>
    let len := max 1 c.length
    Nat.lcm acc len) 1

-- 418. レーマー符号（Lehmer Code）による順列の辞書順ランク計算
def k418_permRank (sigma : Array Nat) : Nat :=
  let n := sigma.size
  Id.run do
    let mut rank : Nat := 0
    for i in [0:n] do
      let mut smallerRight : Nat := 0
      for j in [i + 1:n] do
        if sigma[j]! < sigma[i]! then
          smallerRight := smallerRight + 1
      rank := rank + smallerRight * k401_factorial (n - 1 - i)
    return rank

-- 419. 辞書順ランクからの順列復元（Unrank）
def k419_permUnrank (n rank : Nat) : Array Nat :=
  Id.run do
    let mut avail := List.range n
    let mut rem := rank
    let mut out := Array.mkEmpty n
    for i in [0:n] do
      let f := k401_factorial (n - 1 - i)
      let idx := if f == 0 then 0 else (rem / f) % (max 1 avail.length)
      rem := if f == 0 then 0 else rem % f
      let chosen := avail[idx]!
      out := out.push chosen
      avail := avail.eraseIdx idx
    return out

-- Specification theorems (added refinement).
theorem thm401_factorial_succ (n : Nat) : k401_factorial (n + 1) = (n + 1) * k401_factorial n := rfl
theorem thm401_factorial_pos (n : Nat) : 0 < k401_factorial n := by induction n with | zero => exact Nat.one_pos | succ n ih => simp [k401_factorial, Nat.mul_pos (Nat.succ_pos n) ih]
theorem thm401_binomial_gt (n r : Nat) (h : n < r) : k402_binomial n r = 0 := by simp [k402_binomial, h]
theorem thm401_binomial_example : k402_binomial 5 2 = 10 := by decide
theorem thm401_catalan_example : k403_catalan 4 = 14 := by decide
theorem thm401_stirlingSecond_zero_zero : k405_stirlingSecond 0 0 = 1 := rfl
-- 420. 次の辞書順順列生成（Next Permutation アルゴリズム）
def k420_nextPermutation (p : Array Nat) : Option (Array Nat) :=
  let n := p.size
  if n < 2 then none
  else Id.run do
    -- 1. p[i] < p[i + 1] を満たす最大の i を探索
    let mut pivot : Option Nat := none
    for rev in [0:n - 1] do
      let i := n - 2 - rev
      if pivot.isNone && p[i]! < p[i + 1]! then
        pivot := some i
    match pivot with
    | none => return none
    | some i =>
      -- 2. p[i] < p[j] を満たす最大の j を探索
      let mut swapIdx := i + 1
      for rev in [0:n - 1 - i] do
        let j := n - 1 - rev
        if p[j]! > p[i]! then
          swapIdx := j
          break
      let mut arr := p.swapIfInBounds i swapIdx
      -- 3. i + 1 以降を反転
      let mut l := i + 1
      let mut r := n - 1
      while l < r do
        arr := arr.swapIfInBounds l r
        l := l + 1
        r := r - 1
      return some arr
