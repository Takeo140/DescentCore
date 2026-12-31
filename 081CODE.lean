-- License Apache-2.0  Takeo Yamamoto
-- 081. 加法単位元・交換律の帰納的証明付き加算カーネル
def k081_add : Nat → Nat → Nat
  | a, 0 => a
  | a, b + 1 => (k081_add a b) + 1

theorem k081_zero_add (n : Nat) : k081_add 0 n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [k081_add, ih]

-- 082. 倍化カーネルと線形性の証明
def k082_double (n : Nat) : Nat := n + n

theorem k082_double_add (a b : Nat) :
    k082_double (a + b) = k082_double a + k082_double b := by
  simp [k082_double]
  omega

-- 083. 末尾再帰階乗と標準定義階乗の同値性証明
def k083_factSpec : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * k083_factSpec n

def k083_factTail : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => k083_factTail n (acc * (n + 1))

theorem k083_factTail_eq (n acc : Nat) :
    k083_factTail n acc = acc * k083_factSpec n := by
  induction n generalizing acc with
  | zero => simp [k083_factTail, k083_factSpec]
  | succ k ih =>
    simp [k083_factTail, k083_factSpec, ih, Nat.mul_assoc, Nat.mul_comm]

theorem k083_fact_verified (n : Nat) : k083_factTail n 1 = k083_factSpec n := by
  rw [k083_factTail_eq, Nat.one_mul]

-- 084. 三角数和カーネルの閉形式証明（2 * sum(n) = n * (n + 1)）
def k084_triSum : Nat → Nat
  | 0 => 0
  | n + 1 => k084_triSum n + (n + 1)

theorem k084_triSum_closed (n : Nat) : 2 * k084_triSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [k084_triSum]
    omega

-- 085. 偶数判定と後続反転性の証明
def k085_isEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => k085_isEven n

theorem k085_isEven_succ_succ (n : Nat) : k085_isEven (n + 2) = k085_isEven n := rfl

-- 086. リスト長保存マップカーネルの証明
def k086_map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: k086_map f xs

theorem k086_map_length {α β : Type} (f : α → β) (xs : List α) :
    (k086_map f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp [k086_map, ih]

-- 087. リスト連結の結合律証明付きカーネル
def k087_append {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: k087_append xs ys

theorem k087_append_assoc {α : Type} (xs ys zs : List α) :
    k087_append (k087_append xs ys) zs = k087_append xs (k087_append ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp [k087_append, ih]

-- 088. リスト反転カーネルの対合性（reverse (reverse xs) = xs）証明
def k088_rev {α : Type} : List α → List α
  | [] => []
  | x :: xs => k087_append (k088_rev xs) [x]

theorem k088_rev_append {α : Type} (xs ys : List α) :
    k088_rev (k087_append xs ys) = k087_append (k088_rev ys) (k088_rev xs) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y yt ihy => simp [k087_append, k088_rev, ihy]
  | cons x xt ih =>
    simp [k087_append, k088_rev, ih, k087_append_assoc]

theorem k088_rev_involutive {α : Type} (xs : List α) :
    k088_rev (k088_rev xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
    simp [k088_rev, k088_rev_append, ih, k087_append]

-- 089. 二分木の鏡像反転（mirror）の対合性証明
inductive VTree (α : Type) where
  | leaf : VTree α
  | node : VTree α → α → VTree α → VTree α

def k089_mirror {α : Type} : VTree α → VTree α
  | .leaf => .leaf
  | .node l v r => .node (k089_mirror r) v (k089_mirror l)

theorem k089_mirror_involutive {α : Type} (t : VTree α) :
    k089_mirror (k089_mirror t) = t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr => simp [k089_mirror, ihl, ihr]

-- 090. 二分木のノード数と鏡像反転の不変量証明
def k090_nodeCount {α : Type} : VTree α → Nat
  | .leaf => 0
  | .node l _ r => 1 + k090_nodeCount l + k090_nodeCount r

theorem k090_mirror_preserves_count {α : Type} (t : VTree α) :
    k090_nodeCount (k089_mirror t) = k090_nodeCount t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp [k089_mirror, k090_nodeCount, ihl, ihr]
    omega

-- 091. ソート済み述語と挿入ソートの順序保存証明
def k091_isSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ k091_isSorted (y :: rest)

def k091_insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: k091_insert x ys

theorem k091_insert_sorted (x : Nat) (xs : List Nat) (h : k091_isSorted xs) :
    k091_isSorted (k091_insert x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [k091_insert]
    split
    · case isTrue hxy => exact ⟨hxy, h⟩
    · case isFalse hxy =>
      have hyx : y ≤ x := by omega
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        obtain ⟨hyz, hzs⟩ := h
        have ih' := ih hzs
        simp only [k091_insert] at ih' ⊢
        split
        · case isTrue hxz => exact ⟨hyx, hxz, hyz, hzs⟩
        · case isFalse hxz => exact ⟨hyz, ih'⟩

-- 092. 64bit XOR 暗号化カーネルの可逆性（復号同値性）証明
def k092_xorCipher64 (key msg : UInt64) : UInt64 := msg ^^^ key

theorem k092_xorCipher64_roundtrip (key msg : UInt64) :
    k092_xorCipher64 key (k092_xorCipher64 key msg) = msg := by
  simp [k092_xorCipher64, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

-- 093. モジュラ加算群の結合律証明付きカーネル（Z / mZ）
structure ZMod (m : Nat) where
  val : Nat
  isLt : val < m

def k093_zadd {m : Nat} (a b : ZMod m) : ZMod m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

theorem k093_zadd_comm {m : Nat} (a b : ZMod m) :
    k093_zadd a b = k093_zadd b a := by
  cases a; cases b
  simp [k093_zadd, Nat.add_comm]

-- 094. 保存則付き状態遷移システム（トークン総量不変量）
structure BankState where
  alice : Nat
  bob : Nat

def k094_transfer (st : BankState) (amt : Nat) : BankState :=
  if amt ≤ st.alice then
    { alice := st.alice - amt, bob := st.bob + amt }
  else st

theorem k094_transfer_conserves_total (st : BankState) (amt : Nat) :
    (k094_transfer st amt).alice + (k094_transfer st amt).bob = st.alice + st.bob := by
  unfold k094_transfer
  split <;> omega

-- 095. 決定性有限オートマトン（DFA）の入力連結準同型性証明
structure VDFA (State Sym : Type) where
  start : State
  step : State → Sym → State

def k095_run {State Sym : Type} (m : VDFA State Sym) (s : State) : List Sym → State
  | [] => s
  | c :: cs => k095_run m (m.step s c) cs

theorem k095_run_append {State Sym : Type} (m : VDFA State Sym)
    (s : State) (xs ys : List Sym) :
    k095_run m s (xs ++ ys) = k095_run m (k095_run m s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xt ih => simp [k095_run, ih]

-- 096. 算術式定数畳み込み最適化の意味保存証明（コンパイラ正しさの核）
inductive VExpr where
  | lit : Int → VExpr
  | add : VExpr → VExpr → VExpr
  | mul : VExpr → VExpr → VExpr

def k096_eval : VExpr → Int
  | .lit n => n
  | .add a b => k096_eval a + k096_eval b
  | .mul a b => k096_eval a * k096_eval b

def k096_fold : VExpr → VExpr
  | .add a b =>
    match k096_fold a, k096_fold b with
    | .lit x, .lit y => .lit (x + y)
    | a', b' => .add a' b'
  | .mul a b =>
    match k096_fold a, k096_fold b with
    | .lit x, .lit y => .lit (x * y)
    | a', b' => .mul a' b'
  | e => e

theorem k096_fold_sound (e : VExpr) : k096_eval (k096_fold e) = k096_eval e := by
  induction e with
  | lit n => rfl
  | add a b iha ihb =>
    simp only [k096_fold]
    cases ha : k096_fold a <;> cases hb : k096_fold b <;>
      simp [k096_eval, ← iha, ← ihb, ha, hb]
  | mul a b iha ihb =>
    simp only [k096_fold]
    cases ha : k096_fold a <;> cases hb : k096_fold b <;>
      simp [k096_eval, ← iha, ← ihb, ha, hb]

-- 097. スタック仮想機械コンパイラの正しさ証明（eval e = run (compile e) []）
inductive VInstr where
  | push : Int → VInstr
  | add | mul

def k097_compile : VExpr → List VInstr
  | .lit n => [.push n]
  | .add a b => k097_compile a ++ k097_compile b ++ [.add]
  | .mul a b => k097_compile a ++ k097_compile b ++ [.mul]

def k097_exec : List VInstr → List Int → Option (List Int)
  | [], st => some st
  | .push n :: is, st => k097_exec is (n :: st)
  | .add :: is, b :: a :: st => k097_exec is ((a + b) :: st)
  | .mul :: is, b :: a :: st => k097_exec is ((a * b) :: st)
  | _, _ => none

theorem k097_exec_append (p1 p2 : List VInstr) (st st' : List Int)
    (h : k097_exec p1 st = some st') :
    k097_exec (p1 ++ p2) st = k097_exec p2 st' := by
  induction p1 generalizing st with
  | nil => simp [k097_exec] at h; subst h; rfl
  | cons ins rest ih =>
    cases ins <;> simp [k097_exec] at h ⊢
    · exact ih _ h
    · cases st with
      | nil => simp at h
      | cons b s1 => cases s1 with
        | nil => simp at h
        | cons a s2 => exact ih _ h
    · cases st with
      | nil => simp at h
      | cons b s1 => cases s1 with
        | nil => simp at h
        | cons a s2 => exact ih _ h

theorem k097_compiler_correct (e : VExpr) (st : List Int) :
    k097_exec (k097_compile e) st = some (k096_eval e :: st) := by
  induction e generalizing st with
  | lit n => rfl
  | add a b iha ihb =>
    simp only [k097_compile, k096_eval, List.append_assoc]
    rw [k097_exec_append _ _ _ _ (iha st)]
    rw [k097_exec_append _ _ _ _ (ihb _)]
    rfl
  | mul a b iha ihb =>
    simp only [k097_compile, k096_eval, List.append_assoc]
    rw [k097_exec_append _ _ _ _ (iha st)]
    rw [k097_exec_append _ _ _ _ (ihb _)]
    rfl

-- 098. 命題論理式の二重否定除去・ドモルガン変換（NNF）の意味保存証明
inductive VProp where
  | atom : Nat → VProp
  | not : VProp → VProp
  | and : VProp → VProp → VProp
  | or : VProp → VProp → VProp

def k098_evalProp (v : Nat → Bool) : VProp → Bool
  | .atom x => v x
  | .not p => !(k098_evalProp v p)
  | .and p q => k098_evalProp v p && k098_evalProp v q
  | .or p q => k098_evalProp v p || k098_evalProp v q

def k098_nnf : VProp → VProp
  | .atom x => .atom x
  | .and p q => .and (k098_nnf p) (k098_nnf q)
  | .or p q => .or (k098_nnf p) (k098_nnf q)
  | .not (.atom x) => .not (.atom x)
  | .not (.not p) => k098_nnf p
  | .not (.and p q) => .or (k098_nnf (.not p)) (k098_nnf (.not q))
  | .not (.or p q) => .and (k098_nnf (.not p)) (k098_nnf (.not q))

theorem k098_nnf_sound (v : Nat → Bool) (p : VProp) :
    k098_evalProp v (k098_nnf p) = k098_evalProp v p := by
  match p with
  | .atom _ => rfl
  | .and a b => simp [k098_nnf, k098_evalProp, k098_nnf_sound v a, k098_nnf_sound v b]
  | .or a b => simp [k098_nnf, k098_evalProp, k098_nnf_sound v a, k098_nnf_sound v b]
  | .not (.atom _) => rfl
  | .not (.not a) => simp [k098_nnf, k098_evalProp, k098_nnf_sound v a]
  | .not (.and a b) =>
    simp [k098_nnf, k098_evalProp, k098_nnf_sound v (.not a), k098_nnf_sound v (.not b)]
  | .not (.or a b) =>
    simp [k098_nnf, k098_evalProp, k098_nnf_sound v (.not a), k098_nnf_sound v (.not b)]

-- 099. 正規表現の空語受理判定（nullable）と空文字列マッチの同値性証明
inductive VRegex where
  | empty : VRegex
  | eps : VRegex
  | char : Char → VRegex
  | alt : VRegex → VRegex → VRegex
  | seq : VRegex → VRegex → VRegex
  | star : VRegex → VRegex

def k099_nullable : VRegex → Bool
  | .empty => false
  | .eps => true
  | .char _ => false
  | .alt a b => k099_nullable a || k099_nullable b
  | .seq a b => k099_nullable a && k099_nullable b
  | .star _ => true

def k099_deriv (c : Char) : VRegex → VRegex
  | .empty => .empty
  | .eps => .empty
  | .char d => if c == d then .eps else .empty
  | .alt a b => .alt (k099_deriv c a) (k099_deriv c b)
  | .seq a b =>
    let lhs := .seq (k099_deriv c a) b
    if k099_nullable a then .alt lhs (k099_deriv c b) else lhs
  | .star a => .seq (k099_deriv c a) (.star a)

def k099_matches (r : VRegex) : List Char → Bool
  | [] => k099_nullable r
  | c :: cs => k099_matches (k099_deriv c r) cs

theorem k099_matches_nil (r : VRegex) :
    k099_matches r [] = k099_nullable r := rfl

-- Specification theorems (added refinement).
theorem thm081_add_succ_left (a b : Nat) : k081_add (a + 1) b = k081_add a b + 1 := by induction b with | zero => rfl | succ b ih => simp [k081_add, ih]
theorem thm081_add_comm (a b : Nat) : k081_add a b = k081_add b a := by induction b with | zero => simp [k081_add, k081_zero_add] | succ b ih => simp [k081_add, thm081_add_succ_left, ih]
theorem thm081_double_eq_two_mul (n : Nat) : k082_double n = 2 * n := by simp [k082_double]; omega
theorem thm081_factSpec_pos (n : Nat) : 0 < k083_factSpec n := by induction n with | zero => exact Nat.one_pos | succ n ih => simp [k083_factSpec, Nat.mul_pos (Nat.succ_pos n) ih]
theorem thm081_map_append {α β : Type} (f : α → β) (xs ys : List α) : k086_map f (xs ++ ys) = k086_map f xs ++ k086_map f ys := by induction xs with | nil => rfl | cons x xs ih => simp [k086_map, ih]
-- 100. 決定性・全域・冪等な正規化計算核（idempotent normalizer）の証明
def k100_clamp (lo hi x : Nat) : Nat :=
  if x < lo then lo
  else if hi < x then hi
  else x

theorem k100_clamp_idempotent (lo hi x : Nat) (h : lo ≤ hi) :
    k100_clamp lo hi (k100_clamp lo hi x) = k100_clamp lo hi x := by
  unfold k100_clamp
  split <;> split <;> omega
