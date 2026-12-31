-- License Apache-2.0  Takeo Yamamoto
-- 141. 文字リストの共通接頭辞長（Longest Common Prefix）
def k141_lcpLength {α : Type} [BEq α] : List α → List α → Nat
  | [], _ | _, [] => 0
  | x :: xs, y :: ys => if x == y then 1 + k141_lcpLength xs ys else 0

-- 142. 同一長リストのハミング距離（不一致要素数）
def k142_hammingDist {α : Type} [BEq α] : List α → List α → Nat
  | [], _ | _, [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + k142_hammingDist xs ys

-- 143. 回文判定（文字列）
def k143_isPalindrome (s : String) : Bool :=
  let cs := s.toList
  cs == cs.reverse

-- 144. ナイーブ文字列探索（最初に一致する開始位置を返す）
def k144_findSubstring (haystack needle : String) : Option Nat :=
  let h := haystack.toList
  let n := needle.toList
  if n.isEmpty then some 0
  else
    let rec go (idx : Nat) (cur : List Char) (fuel : Nat) : Option Nat :=
      match fuel, cur with
      | 0, _ | _, [] => none
      | f + 1, _ :: rest =>
        if k141_lcpLength cur n == n.length then some idx
        else go (idx + 1) rest f
    go 0 h (h.length + 1)

-- 145. KMP 接頭辞関数（Failure Function / LPS 配列構築）
def k145_computeLPS (pat : Array Char) : Array Nat :=
  if pat.size == 0 then #[]
  else Id.run do
    let mut lps := Array.replicate pat.size 0
    let mut len := 0
    let mut i := 1
    while i < pat.size do
      if pat[i]! == pat[len]! then
        len := len + 1
        lps := lps.set! i len
        i := i + 1
      else if len != 0 then
        len := lps[len - 1]!
      else
        lps := lps.set! i 0
        i := i + 1
    return lps

-- 146. KMP パターン照合カーネル（最初の一致インデックスを返す）
def k146_kmpSearch (text pat : String) : Option Nat :=
  let t := text.toList.toArray
  let p := pat.toList.toArray
  if p.size == 0 then some 0
  else if t.size < p.size then none
  else Id.run do
    let lps := k145_computeLPS p
    let mut i := 0
    let mut j := 0
    while i < t.size do
      if t[i]! == p[j]! then
        i := i + 1
        j := j + 1
        if j == p.size then
          return some (i - j)
      else if j != 0 then
        j := lps[j - 1]!
      else
        i := i + 1
    return none

-- 147. FNV-1a 64bit ハッシュカーネル（バイト列）
def k147_fnv1a64 (bytes : Array UInt8) : UInt64 :=
  let offsetBasis : UInt64 := 14695981039346656037
  let fnvPrime : UInt64 := 1099511628211
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * fnvPrime) offsetBasis

-- 148. djb2 64bit 文字列ハッシュカーネル
def k148_djb2_64 (s : String) : UInt64 :=
  s.toList.foldl (fun h c => h * 33 + c.toNat.toUInt64) 5381

-- 149. ローリングハッシュ（多項式ハッシュ基数 base, 法 m の値列生成）
def k149_rollingHashes (xs : Array Nat) (win base m : Nat) : Array Nat :=
  if m == 0 || win == 0 || xs.size < win then #[]
  else
    let outLen := xs.size - win + 1
    Array.ofFn (n := outLen) fun i =>
      let rec poly (k acc : Nat) : Nat :=
        if h : k < win then
          poly (k + 1) ((acc * base + xs[i.val + k]!) % m)
        else acc
      termination_by win - k
      poly 0 0

-- 150. 要素頻度テーブル（連想リスト構築）
def k150_frequencies {α : Type} [BEq α] (xs : List α) : List (α × Nat) :=
  let rec insertFreq (x : α) : List (α × Nat) → List (α × Nat)
    | [] => [(x, 1)]
    | (k, c) :: rest => if k == x then (k, c + 1) :: rest else (k, c) :: insertFreq x rest
  xs.foldl (fun acc x => insertFreq x acc) []

-- 151. 最頻要素（Mode）抽出カーネル
def k151_mode {α : Type} [BEq α] (xs : List α) : Option (α × Nat) :=
  let freqs := k150_frequencies xs
  freqs.foldl (fun best cur =>
    match best with
    | none => some cur
    | some (_, bCnt) => if cur.snd > bCnt then some cur else best
  ) none

-- 152. 要素多様性（ユニーク要素数）カーネル
def k152_uniqueCount {α : Type} [BEq α] (xs : List α) : Nat :=
  (k150_frequencies xs).length

-- 153. 2分布間の全変動距離（Total Variation Distance × 2 の整数化スコア）
def k153_tvdTimes2 (p q : Array Nat) : Nat :=
  let n := min p.size q.size
  let rec go (i acc : Nat) : Nat :=
    if h : i < n then
      let diff := if p[i]! ≥ q[i]! then p[i]! - q[i]! else q[i]! - p[i]!
      go (i + 1) (acc + diff)
    else acc
  termination_by n - i
  go 0 0

-- 154. 整数頻度分布からのシャノンエントロピー近似値（log2 固定小数スケール × 1000）
def k154_log2Floor (x : Nat) : Nat :=
  if x ≤ 1 then 0
  else
    let rec go (v k fuel : Nat) : Nat :=
      match fuel with
      | 0 => k
      | f + 1 => if v < 2 then k else go (v / 2) (k + 1) f
    go x 0 (x + 1)

def k154_entropyScaled1000 (counts : Array Nat) : Nat :=
  let total := counts.foldl (· + ·) 0
  if total == 0 then 0
  else
    counts.foldl (fun acc c =>
      if c == 0 then acc
      else
        -- -p log2 p ≈ (c / total) * log2(total / c)
        let ratio := if c == 0 then 1 else total / c
        let w := k154_log2Floor ratio
        acc + (c * w * 1000) / total
    ) 0

-- 155. クロスエントロピー近似スコア（経験カウント c と基準重み w の内積正規化）
def k155_crossEntropyProxy (counts weights : Array Nat) : Nat :=
  let n := min counts.size weights.size
  let total := counts.foldl (· + ·) 0
  if total == 0 then 0
  else
    let rec go (i acc : Nat) : Nat :=
      if h : i < n then
        go (i + 1) (acc + counts[i]! * weights[i]!)
      else acc
    termination_by n - i
    (go 0 0) / total

-- 156. ジニ不純度（Gini Impurity × 10000 整数カーネル）
def k156_giniImpurity10000 (counts : Array Nat) : Nat :=
  let total := counts.foldl (· + ·) 0
  if total == 0 then 0
  else
    let sumSq := counts.foldl (fun acc c => acc + c * c) 0
    10000 - (sumSq * 10000) / (total * total)

-- 157. 情報利得（分割前ジニ不純度 − 子集合重み付きジニ不純度）
def k157_infoGainGini10000 (leftCounts rightCounts : Array Nat) : Int :=
  let nL := leftCounts.foldl (· + ·) 0
  let nR := rightCounts.foldl (· + ·) 0
  let nTot := nL + nR
  if nTot == 0 then 0
  else
    let combined := Array.ofFn (n := max leftCounts.size rightCounts.size) fun i =>
      let a := if h : i.val < leftCounts.size then leftCounts[i.val]! else 0
      let b := if h : i.val < rightCounts.size then rightCounts[i.val]! else 0
      a + b
    let gParent := Int.ofNat (k156_giniImpurity10000 combined)
    let gL := Int.ofNat (k156_giniImpurity10000 leftCounts)
    let gR := Int.ofNat (k156_giniImpurity10000 rightCounts)
    let weightedChild := (Int.ofNat nL * gL + Int.ofNat nR * gR) / Int.ofNat nTot
    gParent - weightedChild

-- 158. 1バイト CRC-8（多項式 0x07）計算カーネル
def k158_crc8 (bytes : Array UInt8) : UInt8 :=
  let poly : UInt8 := 0x07
  bytes.foldl (fun crc b =>
    let cur := crc ^^^ b
    let stepByte (r : UInt8) (_ : Nat) : UInt8 :=
      if (r &&& 0x80) != 0 then (r <<< 1) ^^^ poly else r <<< 1
    (List.range 8).foldl stepByte cur
  ) 0

-- 159. 32bit CRC-32（IEEE 802.3 多項式 0xEDB88320）計算カーネル
def k159_crc32 (bytes : Array UInt8) : UInt32 :=
  let poly : UInt32 := 0xEDB88320
  let init : UInt32 := 0xFFFFFFFF
  let finalCrc := bytes.foldl (fun crc b =>
    let cur := crc ^^^ b.toUInt32
    let stepBit (r : UInt32) (_ : Nat) : UInt32 :=
      if (r &&& 1) != 0 then (r >>> 1) ^^^ poly else r >>> 1
    (List.range 8).foldl stepBit cur
  ) init
  finalCrc ^^^ 0xFFFFFFFF

-- Specification theorems (added refinement).
theorem thm141_lcpLength_nil_left {α : Type} [BEq α] (ys : List α) : k141_lcpLength [] ys = 0 := rfl
theorem thm141_hammingDist_example : k142_hammingDist [1, 2, 3] [1, 9, 3] = 1 := by decide
theorem thm141_isPalindrome_example : k143_isPalindrome "racecar" = true := by decide
theorem thm141_isPalindrome_reject : k143_isPalindrome "lean" = false := by decide
theorem thm141_findSubstring_example : k144_findSubstring "hello" "ll" = some 2 := by decide
-- 160. チェックサム（Adler-32 簡略版：s1, s2 を 65521 で畳み込み）
def k160_adlerLike32 (bytes : Array UInt8) : UInt32 :=
  let modBase : Nat := 65521
  let (s1, s2) := bytes.foldl (fun (a, b) byte =>
    let a' := (a + byte.toNat) % modBase
    let b' := (b + a') % modBase
    (a', b')
  ) (1, 0)
  (s2.toUInt32 <<< 16) ||| s1.toUInt32
