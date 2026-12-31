-- License Apache-2.0  Takeo Yamamoto
-- 121. 二分探索（昇順配列から一致インデックスを返す）
def k121_binarySearch (xs : Array Int) (target : Int) : Option Nat :=
  let rec go (fuel lo hi : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if xs.getD mid 0 == target then some mid
        else if xs.getD mid 0 < target then go fuel (mid + 1) hi
        else go fuel lo mid
      else none
  go (xs.size + 1) 0 xs.size

-- 122. 下限探索（lower_bound: target 以上の最初のインデックス）
def k122_lowerBound (xs : Array Int) (target : Int) : Nat :=
  let rec go (fuel lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if xs.getD mid 0 < target then go fuel (mid + 1) hi
        else go fuel lo mid
      else lo
  go (xs.size + 1) 0 xs.size

-- 123. 上限探索（upper_bound: target より大きい最初のインデックス）
def k123_upperBound (xs : Array Int) (target : Int) : Nat :=
  let rec go (fuel lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if xs.getD mid 0 ≤ target then go fuel (mid + 1) hi
        else go fuel lo mid
      else lo
  go (xs.size + 1) 0 xs.size

-- 124. ソート済み配列における特定値の出現回数カウント
def k124_countSorted (xs : Array Int) (target : Int) : Nat :=
  k123_upperBound xs target - k122_lowerBound xs target

-- 125. クイックソート（燃料付き全域実装）
def k125_quickSort (xs : List Int) : List Int :=
  let rec go (fuel : Nat) (ys : List Int) : List Int :=
    match fuel, ys with
    | 0, _ => ys
    | _, [] => []
    | f + 1, p :: rest =>
      let less := rest.filter (fun x => x < p)
      let eq := p :: rest.filter (fun x => x == p)
      let greater := rest.filter (fun x => x > p)
      go f less ++ eq ++ go f greater
  go (xs.length + 1) xs

-- 126. 選択アルゴリズム（k番目に小さい要素の取得, 0-indexed）
def k126_kthSmallest (xs : List Int) (k : Nat) : Option Int :=
  (k125_quickSort xs)[k]?

-- 127. ソート済みリストの重複除去（unique）
def k127_dedupSorted {α : Type} [BEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then k127_dedupSorted (y :: rest)
    else x :: k127_dedupSorted (y :: rest)

-- 128. 2つの昇順リストの集合積（共通要素抽出）
def k128_sortedIntersect (xs ys : List Int) : List Int :=
  match xs, ys with
  | [], _ | _, [] => []
  | x :: xt, y :: yt =>
    if x == y then x :: k128_sortedIntersect xt yt
    else if x < y then k128_sortedIntersect xt (y :: yt)
    else k128_sortedIntersect (x :: xt) yt

-- 129. 2つの昇順リストの集合差（xs \ ys）
def k129_sortedDiff (xs ys : List Int) : List Int :=
  match xs, ys with
  | [], _ => []
  | _, [] => xs
  | x :: xt, y :: yt =>
    if x == y then k129_sortedDiff xt yt
    else if x < y then x :: k129_sortedDiff xt (y :: yt)
    else k129_sortedDiff (x :: xt) yt

-- 130. 累積和配列（Prefix Sum Array, 長さ n + 1）
def k130_prefixSumArray (xs : Array Int) : Array Int :=
  Id.run do
    let mut pref := Array.replicate (xs.size + 1) 0
    for i in [0:xs.size] do
      pref := pref.set! (i + 1) (pref[i]! + xs[i]!)
    return pref

-- 131. 累積和配列を用いた O(1) 区間和クエリ [l, r)
def k131_rangeSum (pref : Array Int) (l r : Nat) : Int :=
  if l ≥ r || r ≥ pref.size then 0
  else pref[r]! - pref[l]!

-- 132. 差分配列（Difference Array）による区間一様加算更新 [l, r)
def k132_rangeAddDiff (diff : Array Int) (l r : Nat) (delta : Int) : Array Int :=
  let d1 := if l < diff.size then diff.set! l (diff[l]! + delta) else diff
  if r < d1.size then d1.set! r (d1[r]! - delta) else d1

-- 133. 差分配列の復元（累積和による原配列再構築）
def k133_restoreFromDiff (diff : Array Int) : Array Int :=
  if diff.size == 0 then #[]
  else Id.run do
    let mut out := Array.replicate diff.size 0
    let mut cur : Int := 0
    for i in [0:diff.size] do
      cur := cur + diff[i]!
      out := out.set! i cur
    return out

-- 134. スライディングウィンドウ最大値（幅 k）
def k134_slidingMax (xs : Array Int) (k : Nat) : Array Int :=
  if k == 0 || xs.size < k then #[]
  else
    let outLen := xs.size - k + 1
    Array.ofFn (n := outLen) fun i =>
      let rec maxSeg (j : Nat) (best : Int) : Int :=
        if h : j < k then
          let v := xs[i.val + j]!
          maxSeg (j + 1) (if v > best then v else best)
        else best
      termination_by k - j
      maxSeg 1 xs[i.val]!

-- 135. 尺取り法：目標和 target 以上となる最短連続部分配列長
def k135_minSubarrayLenAtLeast (xs : Array Nat) (target : Nat) : Option Nat :=
  Id.run do
    let mut best := xs.size + 1
    let mut sum := 0
    let mut left := 0
    for right in [0:xs.size] do
      sum := sum + xs[right]!
      while sum ≥ target && left ≤ right do
        let len := right - left + 1
        if len < best then best := len
        sum := sum - xs[left]!
        left := left + 1
    return if best > xs.size then none else some best

-- 閉区間構造体 [lo, hi]（136〜138共通）
structure Interval where
  lo : Int
  hi : Int
  deriving BEq

-- 136. 2つの閉区間の交差判定
def k136_overlaps (a b : Interval) : Bool :=
  a.lo ≤ b.hi && b.lo ≤ a.hi

-- 137. オーバーラップする閉区間リストの統合（Interval Merging）
def k137_mergeIntervals (ivs : List Interval) : List Interval :=
  let sorted := ivs.mergeSort (fun a b => a.lo ≤ b.lo)
  let rec go (fuel : Nat) (xs : List Interval) : List Interval :=
    match fuel, xs with
    | _, [] => []
    | _, [x] => [x]
    | 0, x :: _ => [x]
    | fuel + 1, x :: y :: rest =>
      if y.lo ≤ x.hi then
        go fuel ({ lo := x.lo, hi := max x.hi y.hi } :: rest)
      else
        x :: go fuel (y :: rest)
  go sorted.length sorted

-- 138. 貪欲法による最大非重複区間スケジューリング（終了時刻昇順）
def k138_scheduleMaxNonOverlapping (ivs : List Interval) : List Interval :=
  let sorted := ivs.mergeSort (fun a b => a.hi ≤ b.hi)
  let rec go (lastEnd : Option Int) : List Interval → List Interval
    | [] => []
    | iv :: rest =>
      match lastEnd with
      | none => iv :: go (some iv.hi) rest
      | some t =>
        if iv.lo ≥ t then iv :: go (some iv.hi) rest
        else go lastEnd rest
  go none sorted

-- 139. 転倒数カウント（バブル比較による基本カーネル）
def k139_inversionCount (xs : Array Int) : Nat :=
  Id.run do
    let mut cnt := 0
    for i in [0:xs.size] do
      for j in [i + 1:xs.size] do
        if xs[i]! > xs[j]! then
          cnt := cnt + 1
    return cnt

-- Specification theorems (added refinement).
theorem thm121_binarySearch_empty (target : Int) : k121_binarySearch #[] target = none := by rfl
theorem thm121_lowerBound_empty (target : Int) : k122_lowerBound #[] target = 0 := by rfl
theorem thm121_quickSort_example : k125_quickSort [3, 1, 2, 1] = [1, 1, 2, 3] := rfl
theorem thm121_kthSmallest_example : k126_kthSmallest [3, 1, 2] 1 = some 2 := rfl
theorem thm121_dedupSorted_example : k127_dedupSorted [1, 1, 2, 2, 3] = [1, 2, 3] := rfl
-- 140. 投票多数決アルゴリズム（Boyer-Moore Majority Vote）
def k140_majorityCandidate {α : Type} [BEq α] (xs : List α) : Option α :=
  let step : Option α × Nat → α → Option α × Nat
    | (none, _), x => (some x, 1)
    | (some cand, cnt), x =>
      if x == cand then (some cand, cnt + 1)
      else if cnt ≤ 1 then (none, 0)
      else (some cand, cnt - 1)
  (xs.foldl step (none, 0)).fst
