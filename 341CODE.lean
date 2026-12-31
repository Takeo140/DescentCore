-- License Apache-2.0  Takeo Yamamoto
-- 整数2乗根（標準偏差・標準化計算の補助関数）
def isqrtNat (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let rec go (x : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => x
      | f + 1 =>
        let nxt := (x + n / x) / 2
        if nxt >= x then x else go nxt f
    go n 64

-- 整数底2対数近似（スケール S 付きエントロピー・KL情報量計算用: floor(S * log2(x / S))）
def scaledLog2 (scale x : Nat) : Int :=
  if x == 0 || scale == 0 then 0
  else
    -- x / scale の2進桁位置と線形補間
    let rec findShift (v : Nat) (k : Int) (fuel : Nat) : Int × Nat :=
      match fuel with
      | 0 => (k, v)
      | f + 1 =>
        if v >= 2 * scale then findShift (v / 2) (k + 1) f
        else if v < scale && v > 0 then findShift (v * 2) (k - 1) f
        else (k, v)
    let (k, norm) := findShift x 0 64
    let frac : Int := Int.ofNat (norm - scale)
    k * Int.ofNat scale + frac

-- 341. 標本平均（整数除算）
def k341_meanInt (xs : Array Int) : Int :=
  if xs.size == 0 then 0
  else
    let sum := xs.foldl (fun acc v => acc + v) 0
    sum / Int.ofNat xs.size

-- 342. 母分散（スケーリング係数 scale 付き: scale * E[(X - μ)^2]）
def k342_varianceScaled (scale : Int) (xs : Array Int) : Int :=
  if xs.size == 0 then 0
  else
    let n := Int.ofNat xs.size
    let sum := xs.foldl (fun acc v => acc + v) 0
    let sqDiffSum := xs.foldl (fun acc v =>
      let diff := v * n - sum
      acc + diff * diff) 0
    (sqDiffSum * scale) / (n * n * n)

-- 343. 標本共分散（スケーリング係数 scale 付き: scale * Cov(X, Y)）
def k343_covarianceScaled (scale : Int) (xs ys : Array Int) : Int :=
  let nNat := min xs.size ys.size
  if nNat == 0 then 0
  else
    let n := Int.ofNat nNat
    let sx := Id.run do
      let mut s : Int := 0
      for i in [0:nNat] do s := s + xs[i]!
      return s
    let sy := Id.run do
      let mut s : Int := 0
      for i in [0:nNat] do s := s + ys[i]!
      return s
    let covNum := Id.run do
      let mut acc : Int := 0
      for i in [0:nNat] do
        acc := acc + (xs[i]! * n - sx) * (ys[i]! * n - sy)
      return acc
    (covNum * scale) / (n * n * n)

-- 344. ピアソン相関係数の2乗（r^2 * scale, [0, scale] 範囲の決定係数）
def k344_pearsonRSquaredScaled (scale : Int) (xs ys : Array Int) : Int :=
  let nNat := min xs.size ys.size
  if nNat == 0 then 0
  else Id.run do
    let n := Int.ofNat nNat
    let mut sx : Int := 0
    let mut sy : Int := 0
    for i in [0:nNat] do
      sx := sx + xs[i]!
      sy := sy + ys[i]!
    let mut num : Int := 0
    let mut dxx : Int := 0
    let mut dyy : Int := 0
    for i in [0:nNat] do
      let dx := xs[i]! * n - sx
      let dy := ys[i]! * n - sy
      num := num + dx * dy
      dxx := dxx + dx * dx
      dyy := dyy + dy * dy
    let denom := dxx * dyy
    return if denom == 0 then 0 else (num * num * scale) / denom

-- 345. Zスコア標準化（スケーリング係数 scale 付き: scale * (x_i - μ) / σ）
def k345_zScoreScaled (scale : Int) (xs : Array Int) : Array Int :=
  if xs.size == 0 then #[]
  else
    let mu := k341_meanInt xs
    let varS := k342_varianceScaled (scale * scale) xs
    let sigma := Int.ofNat (isqrtNat varS.natAbs)
    if sigma == 0 then Array.replicate xs.size 0
    else xs.map (fun x => ((x - mu) * scale) / sigma)

-- 346. 歪度（Skewness）の分子3次中心積率（スケーリング付き）
def k346_thirdCentralMoment (xs : Array Int) : Int :=
  if xs.size == 0 then 0
  else
    let n := Int.ofNat xs.size
    let sum := xs.foldl (fun acc v => acc + v) 0
    let m3 := xs.foldl (fun acc v =>
      let d := v * n - sum
      acc + d * d * d) 0
    m3 / (n * n * n * n)

-- 347. 尖度（Kurtosis）の4次中心積率（スケーリング付き）
def k347_fourthCentralMoment (xs : Array Int) : Int :=
  if xs.size == 0 then 0
  else
    let n := Int.ofNat xs.size
    let sum := xs.foldl (fun acc v => acc + v) 0
    let m4 := xs.foldl (fun acc v =>
      let d := v * n - sum
      let d2 := d * d
      acc + d2 * d2) 0
    m4 / (n * n * n * n * n)

-- 348. 順序統計量・分位数（パーセンタイル p ∈ [0, 100] 抽出）
def k348_percentileInt (xs : Array Int) (p : Nat) : Option Int :=
  if xs.size == 0 then none
  else
    let sorted := (xs.toList.mergeSort (fun a b => a ≤ b)).toArray
    let clampedP := min p 100
    let idx := ((sorted.size - 1) * clampedP) / 100
    some sorted[idx]!

-- 349. 四分位範囲（IQR = Q3 - Q1）
def k349_iqrInt (xs : Array Int) : Int :=
  match k348_percentileInt xs 75, k348_percentileInt xs 25 with
  | some q3, some q1 => q3 - q1
  | _, _ => 0

-- 350. 中央値絶対偏差（MAD: Median Absolute Deviation）
def k350_madInt (xs : Array Int) : Int :=
  match k348_percentileInt xs 50 with
  | none => 0
  | some med =>
    let absDevs := xs.map (fun x => Int.ofNat (x - med).natAbs)
    (k348_percentileInt absDevs 50).getD 0

-- 351. 重み付き移動平均（WMA: Linear Weighted Moving Average）
def k351_weightedMovingAvg (xs : Array Int) (window : Nat) : Array Int :=
  if window == 0 || xs.size < window then #[]
  else
    let outLen := xs.size - window + 1
    let weightSum := Int.ofNat ((window * (window + 1)) / 2)
    Array.ofFn (n := outLen) fun i =>
      Id.run do
        let mut acc : Int := 0
        for k in [0:window] do
          let w := Int.ofNat (k + 1)
          acc := acc + xs[i.val + k]! * w
        return acc / weightSum

-- 352. 指数平滑移動平均（EMA: alpha / scale スケーリング）
def k352_emaSeries (scale alpha : Int) (xs : Array Int) : Array Int :=
  if xs.size == 0 then #[]
  else Id.run do
    let mut out := Array.mkEmpty xs.size
    let mut cur := xs[0]!
    out := out.push cur
    for i in [1:xs.size] do
      cur := (alpha * xs[i]! + (scale - alpha) * cur) / scale
      out := out.push cur
    return out

-- 353. シャノンエントロピー（整数確率質量 p_i / scale からの情報量 H * scale）
def k353_shannonEntropyScaled (scale : Nat) (probs : Array Nat) : Int :=
  probs.foldl (fun acc p =>
    if p == 0 then acc
    else
      -- - (p / scale) * log2(p / scale) * scale = - p * scaledLog2(scale, p) / scale
      let lg := scaledLog2 scale p
      acc - (Int.ofNat p * lg) / Int.ofNat scale
  ) 0

-- 354. 交差エントロピー（Cross-Entropy H(P, Q) * scale）
def k354_crossEntropyScaled (scale : Nat) (pProbs qProbs : Array Nat) : Int :=
  let n := min pProbs.size qProbs.size
  Id.run do
    let mut acc : Int := 0
    for i in [0:n] do
      let p := pProbs[i]!
      let q := qProbs[i]!
      if p > 0 && q > 0 then
        let lgQ := scaledLog2 scale q
        acc := acc - (Int.ofNat p * lgQ) / Int.ofNat scale
    return acc

-- 355. カルバック・ライブラー情報量（KLダイバージェンス D_KL(P || Q) * scale）
def k355_klDivergenceScaled (scale : Nat) (pProbs qProbs : Array Nat) : Int :=
  let n := min pProbs.size qProbs.size
  Id.run do
    let mut acc : Int := 0
    for i in [0:n] do
      let p := pProbs[i]!
      let q := qProbs[i]!
      if p > 0 && q > 0 then
        -- log2(p / q) = log2((p * scale / q) / scale)
        let ratio := (p * scale) / q
        let lgRatio := scaledLog2 scale ratio
        acc := acc + (Int.ofNat p * lgRatio) / Int.ofNat scale
    return acc

-- 356. イェンセン・シャノン情報量（JSD(P || Q) * scale）
def k356_jsDivergenceScaled (scale : Nat) (pProbs qProbs : Array Nat) : Int :=
  let n := min pProbs.size qProbs.size
  let mProbs := Array.ofFn (n := n) fun i => (pProbs[i]! + qProbs[i]!) / 2
  let klPM := k355_klDivergenceScaled scale pProbs mProbs
  let klQM := k355_klDivergenceScaled scale qProbs mProbs
  (klPM + klQM) / 2

-- 357. ジニ不純度（Gini Impurity * scale: scale * (1 - Σ (p_i / scale)^2)）
def k357_giniImpurityScaled (scale : Nat) (probs : Array Nat) : Nat :=
  let sumSq := probs.foldl (fun acc p => acc + p * p) 0
  let normSq := sumSq / scale
  if normSq >= scale then 0 else scale - normSq

-- 358. 離散マルコフ連鎖の1ステップ状態分布更新（π_{t+1} = π_t * P, スケール scale）
def k358_markovStep (scale : Nat) (dist : Array Nat) (transMat : Array (Array Nat)) : Array Nat :=
  let n := min dist.size transMat.size
  if n == 0 || scale == 0 then #[]
  else
    Array.ofFn (n := n) fun j =>
      Id.run do
        let mut acc : Nat := 0
        for i in [0:n] do
          if j.val < transMat[i]!.size then
            acc := acc + dist[i]! * transMat[i]![j.val]!
        return acc / scale

-- 359. マルコフ連鎖の定常分布近似（べき乗法による steps 回反復）
def k359_markovStationary (scale : Nat) (initDist : Array Nat)
    (transMat : Array (Array Nat)) (steps : Nat) : Array Nat :=
  let rec go (d : Array Nat) (k : Nat) : Array Nat :=
    match k with
    | 0 => d
    | rem + 1 => go (k358_markovStep scale d transMat) rem
  go initDist steps

-- Specification theorems (added refinement).
theorem thm341_isqrtNat_zero : isqrtNat 0 = 0 := rfl
theorem thm341_isqrtNat_sixteen : isqrtNat 16 = 4 := rfl
theorem thm341_isqrtNat_seventeen : isqrtNat 17 = 4 := rfl
theorem thm341_scaledLog2_zero_x (scale : Nat) : scaledLog2 scale 0 = 0 := rfl
theorem thm341_meanInt_empty : k341_meanInt #[] = 0 := rfl
theorem thm341_meanInt_example : k341_meanInt #[1, 2, 3, 4] = 2 := rfl
theorem thm341_varianceScaled_empty (scale : Int) : k342_varianceScaled scale #[] = 0 := rfl
-- 360. ビタビアルゴリズム（隠れマルコフモデル HMM 対数確率最大状態系列復号）
def k360_viterbiDecode (initLogProb : Array Int) (transLogProb : Array (Array Int))
    (emitLogProb : Array (Array Int)) (obs : Array Nat) : Array Nat :=
  let numStates := initLogProb.size
  if numStates == 0 || obs.size == 0 then #[]
  else Id.run do
    let firstObs := obs[0]!
    let mut dp := Array.ofFn (n := numStates) fun s =>
      initLogProb[s.val]! + emitLogProb[s.val]![firstObs]!
    let mut backPtrs : Array (Array Nat) := #[]
    for t in [1:obs.size] do
      let o := obs[t]!
      let mut nextDp := Array.replicate numStates (-1000000000)
      let mut prevBest := Array.replicate numStates 0
      for j in [0:numStates] do
        let mut bestVal : Int := -1000000000
        let mut bestState : Nat := 0
        for i in [0:numStates] do
          let score := dp[i]! + transLogProb[i]![j]! + emitLogProb[j]![o]!
          if i == 0 || score > bestVal then
            bestVal := score
            bestState := i
        nextDp := nextDp.set! j bestVal
        prevBest := prevBest.set! j bestState
      dp := nextDp
      backPtrs := backPtrs.push prevBest
    -- 最終時刻の最良状態からバックトラック
    let mut lastBest : Nat := 0
    let mut lastMax := dp[0]!
    for s in [1:numStates] do
      if dp[s]! > lastMax then
        lastMax := dp[s]!
        lastBest := s
    let mut path := Array.replicate obs.size 0
    path := path.set! (obs.size - 1) lastBest
    let mut cur := lastBest
    for revIdx in [0:backPtrs.size] do
      let t := backPtrs.size - 1 - revIdx
      cur := backPtrs[t]![cur]!
      path := path.set! t cur
    return path
