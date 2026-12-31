-- License Apache-2.0  Takeo Yamamoto
-- 固定長リングバッファ構造体（161〜164共通）
structure RingBuf (α : Type) where
  cap : Nat
  buf : Array α
  head : Nat
  count : Nat

def mkRingBuf {α : Type} (cap : Nat) (defaultVal : α) : RingBuf α :=
  { cap := cap, buf := Array.replicate cap defaultVal, head := 0, count := 0 }

-- 161. リングバッファへの要素追加（満杯時は最古要素を上書き）
def k161_ringPush {α : Type} (rb : RingBuf α) (x : α) : RingBuf α :=
  if rb.cap == 0 then rb
  else
    let tail := (rb.head + rb.count) % rb.cap
    let buf' := rb.buf.set! tail x
    if rb.count < rb.cap then
      { rb with buf := buf', count := rb.count + 1 }
    else
      { rb with buf := buf', head := (rb.head + 1) % rb.cap }

-- 162. リングバッファからの最古要素取り出し（FIFO pop）
def k162_ringPop {α : Type} [Inhabited α] (rb : RingBuf α) : Option (α × RingBuf α) :=
  if rb.cap == 0 || rb.count == 0 then none
  else
    let v := rb.buf[rb.head]!
    let rb' := { rb with head := (rb.head + 1) % rb.cap, count := rb.count - 1 }
    some (v, rb')

-- 163. リングバッファの論理順序リスト化（古い順）
def k163_ringToList {α : Type} [Inhabited α] (rb : RingBuf α) : List α :=
  if rb.cap == 0 then []
  else
    (List.range rb.count).map fun i =>
      rb.buf[(rb.head + i) % rb.cap]!

-- 164. リングバッファ上の移動平均（整数切り捨て）
def k164_ringMeanInt (rb : RingBuf Int) : Int :=
  if rb.count == 0 then 0
  else
    let vals := k163_ringToList rb
    let sum := vals.foldl (· + ·) 0
    sum / Int.ofNat rb.count

-- 165. ストリームの指数移動平均（EMA, alpha = num / den 固定小数更新）
def k165_emaStep (prev cur num den : Int) : Int :=
  if den == 0 then prev
  else (num * cur + (den - num) * prev) / den

def k166_emaStream (xs : List Int) (num den : Int) : List Int :=
  match xs with
  | [] => []
  | x0 :: rest =>
    let rec go (prev : Int) : List Int → List Int
      | [] => []
      | x :: xt =>
        let nxt := k165_emaStep prev x num den
        nxt :: go nxt xt
    x0 :: go x0 rest

-- 167. 状態付きスキャン（scanl：中間累積状態の全履歴出力）
def k167_scanl {α β : Type} (f : β → α → β) (init : β) : List α → List β
  | [] => [init]
  | x :: xs => init :: k167_scanl f (f init x) xs

-- 168. 隣接差分ストリーム（1階差分 Δx_t = x_t - x_{t-1}）
def k168_diffStream : List Int → List Int
  | [] | [_] => []
  | a :: b :: rest => (b - a) :: k168_diffStream (b :: rest)

-- 169. チャンク分割（固定サイズ n ごとのバッチ化）
def k169_chunk {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  if n == 0 then []
  else
    let rec go (ys : List α) (fuel : Nat) : List (List α) :=
      match fuel, ys with
      | 0, _ | _, [] => []
      | f + 1, _ => ys.take n :: go (ys.drop n) f
    go xs (xs.length + 1)

-- 170. ストリームのチャンク境界集計（バッチ単位の畳み込み）
def k170_batchReduce {α β : Type} (batchSize : Nat) (f : β → α → β) (init : β) (xs : List α) : List β :=
  (k169_chunk batchSize xs).map (fun batch => batch.foldl f init)

-- 171. 2本リストの交互マージ（インターリーブ）
def k171_interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xt, y :: yt => x :: y :: k171_interleave xt yt

-- 172. 重み付きラウンドロビン（WRR）1サイクル展開カーネル
def k172_wrrSchedule {α : Type} (weightedItems : List (α × Nat)) : List α :=
  weightedItems.foldl (fun acc (item, w) => acc ++ List.replicate w item) []

-- 173. ラウンドロビンタイムスライス実行カーネル（残余処理時間付きタスク列）
structure SchedTask where
  id : Nat
  rem : Nat

def k173_roundRobin (tasks : List SchedTask) (quantum maxTicks : Nat) : List Nat :=
  if quantum == 0 then []
  else
    let rec go (q : List SchedTask) (ticks : Nat) (log : List Nat) : List Nat :=
      match ticks, q with
      | 0, _ | _, [] => log.reverse
      | t + 1, cur :: rest =>
        if cur.rem ≤ quantum then
          go rest t (cur.id :: log)
        else
          let cur' := { cur with rem := cur.rem - quantum }
          go (rest ++ [cur']) t (cur.id :: log)
    go tasks maxTicks []

-- 174. 優先度付きタスクキュー挿入（優先度数値が大きい順に挿入）
structure PrioTask where
  id : Nat
  prio : Nat

def k174_prioInsert (t : PrioTask) : List PrioTask → List PrioTask
  | [] => [t]
  | x :: xs =>
    if t.prio > x.prio then t :: x :: xs
    else x :: k174_prioInsert t xs

-- 175. トークンバケット・レートリミッタ（時間経過補充＋消費判定）
structure TokenBucket where
  tokens : Nat
  capacity : Nat
  refillRate : Nat

def k175_bucketConsume (tb : TokenBucket) (elapsed cost : Nat) : Bool × TokenBucket :=
  let replenished := min tb.capacity (tb.tokens + elapsed * tb.refillRate)
  if replenished ≥ cost then
    (true, { tb with tokens := replenished - cost })
  else
    (false, { tb with tokens := replenished })

-- 176. リーキーバケット（固定排出レートによるキュー長更新）
structure LeakyBucket where
  level : Nat
  capacity : Nat
  leakRate : Nat

def k176_leakyStep (lb : LeakyBucket) (elapsed incoming : Nat) : Bool × LeakyBucket :=
  let leaked := elapsed * lb.leakRate
  let afterLeak := if lb.level > leaked then lb.level - leaked else 0
  if afterLeak + incoming ≤ lb.capacity then
    (true, { lb with level := afterLeak + incoming })
  else
    (false, { lb with level := afterLeak })

-- 177. ウォーターマーク付き遅延イベントフィルタ（遅延閾値超過イベントの破棄）
structure Event (α : Type) where
  ts : Nat
  payload : α

def k177_filterWatermark {α : Type} (watermark maxDelay : Nat) (evs : List (Event α)) : List (Event α) :=
  evs.filter fun e => e.ts + maxDelay ≥ watermark

-- 178. タンブリングウィンドウ集計（時間幅 windowSize ごとの時刻バケット振り分け）
def k178_windowBucketId (ts windowSize : Nat) : Nat :=
  if windowSize == 0 then 0 else ts / windowSize

-- 179. 状態機械型デバウンス（連続 N 回同じ値が続いたときのみ出力確定）
structure Debouncer (α : Type) where
  candidate : Option α
  streak : Nat
  committed : Option α

def k179_debounceStep {α : Type} [BEq α] (threshold : Nat) (db : Debouncer α) (x : α) : Debouncer α :=
  let (cand', streak') :=
    match db.candidate with
    | some c => if c == x then (some c, db.streak + 1) else (some x, 1)
    | none => (some x, 1)
  let comm' := if streak' ≥ threshold then cand' else db.committed
  { candidate := cand', streak := streak', committed := comm' }

-- Specification theorems (added refinement).
theorem thm161_mkRingBuf_count {α : Type} (cap : Nat) (d : α) : (mkRingBuf cap d).count = 0 := rfl
theorem thm161_ringToList_zero_cap {α : Type} [Inhabited α] (rb : RingBuf α) (h : rb.cap = 0) : k163_ringToList rb = [] := by simp [k163_ringToList, h]
theorem thm161_ringMeanInt_empty (rb : RingBuf Int) (h : rb.count = 0) : k164_ringMeanInt rb = 0 := by simp [k164_ringMeanInt, h]
theorem thm161_emaStep_zero_den (prev cur num : Int) : k165_emaStep prev cur num 0 = prev := rfl
theorem thm161_emaStream_nil (num den : Int) : k166_emaStream [] num den = [] := rfl
theorem thm161_emaStream_singleton (x num den : Int) : k166_emaStream [x] num den = [x] := rfl
-- 180. 2状態ヒステリシス比較器（シュミットトリガ型ノイズ耐性判定）
def k180_schmittTrigger (lowThresh highThresh : Int) (state : Bool) (val : Int) : Bool :=
  if state then
    if val < lowThresh then false else true
  else
    if val > highThresh then true else false
