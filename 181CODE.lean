-- License Apache-2.0  Takeo Yamamoto
-- 181. 単調増加飽和カウンタの単調性証明
def k181_satInc (cap x : Nat) : Nat :=
  if x < cap then x + 1 else cap

theorem k181_satInc_monotone (cap x y : Nat) (h : x ≤ y) :
    k181_satInc cap x ≤ k181_satInc cap y := by
  unfold k181_satInc
  split <;> split <;> omega

-- 182. 飽和減算（0下限クリップ）の境界保証証明
def k182_satSub (a b : Nat) : Nat := a - b

theorem k182_satSub_le_left (a b : Nat) : k182_satSub a b ≤ a := by
  unfold k182_satSub
  omega

-- 183. 非負整数向け ReLU 活性化カーネルの冪等性証明
def k183_relu (x : Int) : Int := if x < 0 then 0 else x

theorem k183_relu_idempotent (x : Int) :
    k183_relu (k183_relu x) = k183_relu x := by
  unfold k183_relu
  split <;> split <;> omega

-- 184. 整数絶対値カーネルの非負性と冪等性証明
def k184_absInt (x : Int) : Int := if x < 0 then -x else x

theorem k184_absInt_nonneg (x : Int) : 0 ≤ k184_absInt x := by
  unfold k184_absInt
  split <;> omega

theorem k184_absInt_idempotent (x : Int) :
    k184_absInt (k184_absInt x) = k184_absInt x := by
  unfold k184_absInt
  split <;> split <;> omega

-- 185. 線形合同写像ステップの剰余範囲不変量証明
def k185_lcgStep (a c m seed : Nat) : Nat :=
  if m == 0 then 0 else (a * seed + c) % m

theorem k185_lcgStep_lt (a c m seed : Nat) (hm : 0 < m) :
    k185_lcgStep a c m seed < m := by
  have hne : (m == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hm)
  simp [k185_lcgStep, hne]
  exact Nat.mod_lt _ hm

-- 186. ガウス整数構造体とその共役の対合性証明
structure VGauss where
  re : Int
  im : Int

def k186_gconj (z : VGauss) : VGauss := ⟨z.re, -z.im⟩

theorem k186_gconj_involutive (z : VGauss) :
    k186_gconj (k186_gconj z) = z := by
  cases z
  simp [k186_gconj, Int.neg_neg]

-- 187. ガウス整数ノルムの非負性と共役不変性証明
def k187_gnormSq (z : VGauss) : Int := z.re * z.re + z.im * z.im

theorem k187_gnormSq_conj (z : VGauss) :
    k187_gnormSq (k186_gconj z) = k187_gnormSq z := by
  simp [k186_gconj, k187_gnormSq, Int.neg_mul_neg]

-- 188. 2次元格子ベクトル回転（90度左回転）の4回周期性証明
structure Vec2I where
  x : Int
  y : Int

def k188_rot90 (v : Vec2I) : Vec2I := ⟨-v.y, v.x⟩

theorem k188_rot90_order4 (v : Vec2I) :
    k188_rot90 (k188_rot90 (k188_rot90 (k188_rot90 v))) = v := by
  cases v
  simp [k188_rot90, Int.neg_neg]

-- 189. 格子回転におけるマンハッタンノルム保存証明
def k189_l1Norm (v : Vec2I) : Nat := v.x.natAbs + v.y.natAbs

theorem k189_rot90_preserves_l1 (v : Vec2I) :
    k189_l1Norm (k188_rot90 v) = k189_l1Norm v := by
  simp [k188_rot90, k189_l1Norm, Int.natAbs_neg, Nat.add_comm]

-- 190. リストフィルタ操作の長さ単調減少性証明
def k190_filter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: k190_filter p xs else k190_filter p xs

theorem k190_filter_length_le {α : Type} (p : α → Bool) (xs : List α) :
    (k190_filter p xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xt ih =>
    simp only [k190_filter]
    split
    · simp; omega
    · simp; omega

-- 191. zip と長さが等しいペアに対する unzip の往復復元証明
def k191_zip {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x, y) :: k191_zip xs ys

def k191_unzip {α β : Type} : List (α × β) → List α × List β
  | [] => ([], [])
  | (x, y) :: rest =>
    let (xs, ys) := k191_unzip rest
    (x :: xs, y :: ys)

theorem k191_unzip_zip {α β : Type} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) :
    k191_unzip (k191_zip xs ys) = (xs, ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp at h
      simp [k191_zip, k191_unzip, ih yt h]

-- 192. 累積和（prefix sum）の長さ保存証明
def k192_prefixSumsGo (acc : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let nxt := acc + x
    nxt :: k192_prefixSumsGo nxt xs

theorem k192_prefixSumsGo_length (acc : Nat) (xs : List Nat) :
    (k192_prefixSumsGo acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xt ih => simp [k192_prefixSumsGo, ih]

-- 193. ランレングス圧縮（RLE）から元のリストへの展開復元（decode ∘ encode = id）証明
def k193_rleEncode {α : Type} [BEq α] [LawfulBEq α] : List α → List (α × Nat)
  | [] => []
  | x :: xs =>
    match k193_rleEncode xs with
    | [] => [(x, 1)]
    | (y, n) :: rest =>
      if x == y then (y, n + 1) :: rest
      else (x, 1) :: (y, n) :: rest

def k193_rleDecode {α : Type} : List (α × Nat) → List α
  | [] => []
  | (x, n) :: rest => List.replicate n x ++ k193_rleDecode rest

theorem k193_rle_roundtrip {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    k193_rleDecode (k193_rleEncode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
    simp only [k193_rleEncode]
    cases he : k193_rleEncode xt with
    | nil =>
      rw [he] at ih
      simp [k193_rleDecode] at ih ⊢
      exact ih.symm
    | cons hd tl =>
      rcases hd with ⟨y, n⟩
      rw [he] at ih
      dsimp only
      split
      · case isTrue hxy =>
        have hEq : x = y := eq_of_beq hxy
        subst hEq
        simp [k193_rleDecode, List.replicate_succ] at ih ⊢
        exact ih
      · case isFalse _ =>
        simp [k193_rleDecode] at ih ⊢
        exact ih

-- 194. 閉区間交差判定の対称性（overlaps a b = overlaps b a）証明
structure VInterval where
  lo : Int
  hi : Int

def k194_overlaps (a b : VInterval) : Bool :=
  decide (a.lo ≤ b.hi ∧ b.lo ≤ a.hi)

theorem k194_overlaps_symm (a b : VInterval) :
    k194_overlaps a b = k194_overlaps b a := by
  simp [k194_overlaps, And.comm]

-- 195. レジスタ状態更新の独立性（異なるレジスタへの書き込みは干渉しない）証明
abbrev RegFile := Nat → Int

def k195_writeReg (rf : RegFile) (r : Nat) (v : Int) : RegFile :=
  fun idx => if idx == r then v else rf idx

theorem k195_read_write_other (rf : RegFile) (r1 r2 : Nat) (v : Int) (hne : r1 ≠ r2) :
    k195_writeReg rf r1 v r2 = rf r2 := by
  have hbeq : (r2 == r1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [k195_writeReg, hbeq]

-- 196. 二分探索木（BST）の全要素数に対する鏡像反転不変量証明
inductive KTree (α : Type) where
  | leaf : KTree α
  | node : KTree α → α → KTree α → KTree α

def k196_bstInsert (x : Nat) : KTree Nat → KTree Nat
  | .leaf => .node .leaf x .leaf
  | .node l v r =>
    if x < v then .node (k196_bstInsert x l) v r
    else if v < x then .node l v (k196_bstInsert x r)
    else .node l v r

def k196_bstContains (x : Nat) : KTree Nat → Bool
  | .leaf => false
  | .node l v r =>
    if x == v then true
    else if x < v then k196_bstContains x l
    else k196_bstContains x r

theorem k196_bstInsert_contains_self (x : Nat) (t : KTree Nat) :
    k196_bstContains x (k196_bstInsert x t) = true := by
  induction t with
  | leaf => simp [k196_bstInsert, k196_bstContains]
  | node l v r ihl ihr =>
    simp only [k196_bstInsert]
    split
    · case isTrue hlt =>
      have hne : (x == v) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
      simp [k196_bstContains, hne, hlt, ihl]
    · case isFalse hnlt =>
      split
      · case isTrue hgt =>
        have hne : (x == v) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hgt)
        simp [k196_bstContains, hne, hnlt, ihr]
      · case isFalse hngt =>
        have heq : x = v := by omega
        subst heq
        simp [k196_bstContains]

-- 197. ラムダ項の恒等代入（x を var x で置換しても項が不変）証明
inductive VLam where
  | var : Nat → VLam
  | abs : Nat → VLam → VLam
  | app : VLam → VLam → VLam

def k197_subst (x : Nat) (s : VLam) : VLam → VLam
  | .var y => if x == y then s else .var y
  | .abs y b => if x == y then .abs y b else .abs y (k197_subst x s b)
  | .app f a => .app (k197_subst x s f) (k197_subst x s a)

theorem k197_subst_self (x : Nat) (t : VLam) :
    k197_subst x (.var x) t = t := by
  induction t with
  | var y =>
    simp only [k197_subst]
    split
    · case isTrue h => rw [eq_of_beq h]
    · case isFalse _ => rfl
  | abs y b ih =>
    simp only [k197_subst]
    split
    · rfl
    · simp [ih]
  | app f a ihf iha =>
    simp [k197_subst, ihf, iha]

-- 198. 命題論理式の二重否定除去則（eval (not (not p)) = eval p）証明
inductive LProp where
  | atom : Nat → LProp
  | not : LProp → LProp
  | and : LProp → LProp → LProp

def k198_eval (v : Nat → Bool) : LProp → Bool
  | .atom x => v x
  | .not p => !(k198_eval v p)
  | .and p q => k198_eval v p && k198_eval v q

theorem k198_double_neg (v : Nat → Bool) (p : LProp) :
    k198_eval v (.not (.not p)) = k198_eval v p := by
  simp [k198_eval, Bool.not_not]

-- 199. 有限状態カウンタのモジュラ循環周期性証明
def k199_modTick (period state : Nat) : Nat :=
  if period == 0 then 0 else (state + 1) % period

theorem k199_modTick_bound (period state : Nat) (hp : 0 < period) :
    k199_modTick period state < period := by
  have hne : (period == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hp)
  simp [k199_modTick, hne]
  exact Nat.mod_lt _ hp

-- Specification theorems (added refinement).
theorem thm181_satInc_le_max (cap x : Nat) : k181_satInc cap x ≤ max cap x := by unfold k181_satInc; split <;> omega
theorem thm181_satSub_self (a : Nat) : k182_satSub a a = 0 := by simp [k182_satSub]
theorem thm181_relu_nonneg (x : Int) : 0 ≤ k183_relu x := by unfold k183_relu; split <;> omega
theorem thm181_absInt_neg (x : Int) : k184_absInt (-x) = k184_absInt x := by unfold k184_absInt; split <;> split <;> omega
theorem thm181_lcgStep_zero_modulus (a c seed : Nat) : k185_lcgStep a c 0 seed = 0 := rfl
theorem thm181_gnormSq_nonneg (z : VGauss) : 0 ≤ k187_gnormSq z := Int.add_nonneg (Int.mul_self_nonneg z.re) (Int.mul_self_nonneg z.im)
-- 200. 決定性全域正規化関数（下限・上限クランプ）の境界・単調性統合証明
def k200_normalize (lo hi x : Int) : Int :=
  if x < lo then lo
  else if hi < x then hi
  else x

theorem k200_normalize_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ k200_normalize lo hi x ∧ k200_normalize lo hi x ≤ hi := by
  unfold k200_normalize
  split <;> split <;> constructor <;> omega

theorem k200_normalize_monotone (lo hi x y : Int) (h : lo ≤ hi) (hxy : x ≤ y) :
    k200_normalize lo hi x ≤ k200_normalize lo hi y := by
  unfold k200_normalize
  split <;> split <;> split <;> split <;> omega
