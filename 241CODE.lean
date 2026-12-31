-- License Apache-2.0  Takeo Yamamoto
-- 241. 64bit ビット集合：指定位置ビットのセット（OR マスク）
def k241_bitSet64 (mask : UInt64) (idx : UInt64) : UInt64 :=
  if idx >= 64 then mask else mask ||| (1 <<< idx)

-- 242. 64bit ビット集合：指定位置ビットのクリア（AND NOT マスク）
def k242_bitClear64 (mask : UInt64) (idx : UInt64) : UInt64 :=
  if idx >= 64 then mask else mask &&& (~~~(1 <<< idx))

-- 243. 64bit ビット集合：指定位置ビットの反転（XOR マスク）
def k243_bitToggle64 (mask : UInt64) (idx : UInt64) : UInt64 :=
  if idx >= 64 then mask else mask ^^^ (1 <<< idx)

-- 244. 64bit ビット集合：指定位置ビットの参照判定
def k244_bitTest64 (mask : UInt64) (idx : UInt64) : Bool :=
  if idx >= 64 then false else ((mask >>> idx) &&& 1) == 1

-- 245. 最下位セットビット（LSB）の抽出（x &&& (-x) 相当）
def k245_lowestSetBit64 (x : UInt64) : UInt64 :=
  if x == 0 then 0 else x &&& (0 - x)

-- 246. 最下位セットビット（LSB）のクリア（x &&& (x - 1)）
def k246_clearLowestSetBit64 (x : UInt64) : UInt64 :=
  if x == 0 then 0 else x &&& (x - 1)

-- 247. 先頭ゼロビット数カウント（CLZ: Count Leading Zeros, 64bit）
def k247_clz64 (x : UInt64) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | k + 1 =>
      let bitIdx := k.toUInt64
      if ((x >>> bitIdx) &&& 1) == 1 then acc
      else go k (acc + 1)
  go 64 0

-- 248. 末尾ゼロビット数カウント（CTZ: Count Trailing Zeros, 64bit）
def k248_ctz64 (x : UInt64) : Nat :=
  let rec go (fuel idx acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if idx >= 64 then acc
      else if ((x >>> idx.toUInt64) &&& 1) == 1 then acc
      else go fuel (idx + 1) (acc + 1)
  go 65 0 0

-- 249. 64bit ビット列の左右反転（Bit Reversal）
def k249_bitReverse64 (x : UInt64) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    match i with
    | 0 => acc
    | rem + 1 =>
      let srcIdx := (63 - rem).toUInt64
      let dstIdx := rem.toUInt64
      let bit := (x >>> srcIdx) &&& 1
      go rem (acc ||| (bit <<< dstIdx))
  go 64 0

-- 250. グレイコード変換（バイナリ → グレイ符号）
def k250_toGray64 (n : UInt64) : UInt64 :=
  n ^^^ (n >>> 1)

-- 251. グレイコード逆変換（グレイ符号 → バイナリ）
def k251_fromGray64 (g : UInt64) : UInt64 :=
  let rec go (fuel : Nat) (shift acc : UInt64) : UInt64 :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if shift >= 64 then acc
      else go fuel (shift <<< 1) (acc ^^^ (acc >>> shift))
  go 7 1 g

-- 252. 2次元座標のモートン符号化（Z曲線ビットインターリーブ, 32bit×2 → 64bit）
def k252_mortonEncode2D (x y : UInt32) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    match i with
    | 0 => acc
    | rem + 1 =>
      let idx := rem.toUInt64
      let bx := (x.toUInt64 >>> idx) &&& 1
      let by_ := (y.toUInt64 >>> idx) &&& 1
      let interleaved := (bx <<< (2 * idx)) ||| (by_ <<< (2 * idx + 1))
      go rem (acc ||| interleaved)
  go 32 0

-- 253. モートン符号からの2次元座標復号（64bit → 32bit×2）
def k253_mortonDecode2D (code : UInt64) : UInt32 × UInt32 :=
  let rec go (i : Nat) (ax ay : UInt64) : UInt32 × UInt32 :=
    match i with
    | 0 => (ax.toUInt32, ay.toUInt32)
    | rem + 1 =>
      let idx := rem.toUInt64
      let bx := (code >>> (2 * idx)) &&& 1
      let by_ := (code >>> (2 * idx + 1)) &&& 1
      go rem (ax ||| (bx <<< idx)) (ay ||| (by_ <<< idx))
  go 32 0 0

-- 254. SplitMix64 擬似乱数ステップ・ミキサーカーネル
def k254_splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let nextState := state + 0x9e3779b97f4a7c15
  let z0 := nextState
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  let out := z2 ^^^ (z2 >>> 31)
  (out, nextState)

-- 255. Xorshift64 擬似乱数生成器ステップ
def k255_xorshift64 (state : UInt64) : UInt64 :=
  let s0 := if state == 0 then 0x853c49e6748fea9b else state
  let s1 := s0 ^^^ (s0 <<< 13)
  let s2 := s1 ^^^ (s1 >>> 7)
  s2 ^^^ (s2 <<< 17)

-- 256. ARX 型（Add-Rotate-Xor）クォーターラウンドプリミティブ（ChaCha風 32bit 状態遷移）
def k256_rotl32 (x r : UInt32) : UInt32 :=
  let s := r &&& 31
  if s == 0 then x else (x <<< s) ||| (x >>> (32 - s))

def k256_arxQuarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b; let d1 := k256_rotl32 (d ^^^ a1) 16
  let c1 := c + d1; let b1 := k256_rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1; let d2 := k256_rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2; let b2 := k256_rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

-- 257. ファイステル構造（Feistel Network）汎用ラウンド関数適用カーネル
def k257_feistelRound (roundFn : UInt32 → UInt32 → UInt32) (subkey : UInt32)
    (block : UInt32 × UInt32) : UInt32 × UInt32 :=
  let (l, r) := block
  (r, l ^^^ roundFn r subkey)

-- 258. 定数時間バイト配列比較（タイミング攻撃耐性 XOR 累積判定）
def k258_constTimeEqBytes (a b : Array UInt8) : Bool :=
  if a.size != b.size then false
  else Id.run do
    let mut diff : UInt8 := 0
    for i in [0:a.size] do
      diff := diff ||| (a[i]! ^^^ b[i]!)
    return diff == 0

-- 259. 符号なし整数の LEB128（可変長整数）エンコード
def k259_encodeULEB128 (n : Nat) : List UInt8 :=
  let rec go (v : Nat) (fuel : Nat) : List UInt8 :=
    match fuel with
    | 0 => []
    | f + 1 =>
      let byte : UInt8 := (v % 128).toUInt8
      let next := v / 128
      if next == 0 then [byte]
      else (byte ||| 0x80) :: go next f
  go n 16

-- Specification theorems (added refinement).
theorem thm241_bitSet64_out_of_range (mask : UInt64) : k241_bitSet64 mask 64 = mask := rfl
theorem thm241_bitClear64_out_of_range (mask : UInt64) : k242_bitClear64 mask 64 = mask := rfl
theorem thm241_bitTest64_out_of_range (mask : UInt64) : k244_bitTest64 mask 64 = false := rfl
theorem thm241_bitTest64_example : k244_bitTest64 8 3 = true := rfl
theorem thm241_lowestSetBit64_zero : k245_lowestSetBit64 0 = 0 := rfl
theorem thm241_clz64_one : k247_clz64 1 = 63 := rfl
theorem thm241_ctz64_eight : k248_ctz64 8 = 3 := by decide
-- 260. LEB128 バイト列のデコード（消費バイト数付き）
def k260_decodeULEB128 (bytes : List UInt8) : Option (Nat × List UInt8) :=
  let rec go (bs : List UInt8) (shift acc fuel : Nat) : Option (Nat × List UInt8) :=
    match fuel, bs with
    | 0, _ | _, [] => none
    | f + 1, b :: rest =>
      let low := (b &&& 0x7F).toNat
      let acc' := acc + (low <<< shift)
      if (b &&& 0x80) == 0 then some (acc', rest)
      else go rest (shift + 7) acc' f
  go bytes 0 0 16
