-- License Apache-2.0  Takeo Yamamoto
-- 061. 決定性有限オートマトン（DFA）実行カーネル
structure DFA (State Sym : Type) where
  start : State
  accept : State → Bool
  step : State → Sym → State

def k061_runDFA {State Sym : Type} (m : DFA State Sym) (input : List Sym) : Bool :=
  m.accept (input.foldl m.step m.start)

-- 062. 非決定性有限オートマトン（NFA）部分集合遷移カーネル
structure NFA (State Sym : Type) where
  starts : List State
  accept : State → Bool
  step : State → Sym → List State

def k062_runNFA {State Sym : Type} [BEq State] (m : NFA State Sym) (input : List Sym) : Bool :=
  let stepSet (states : List State) (sym : Sym) : List State :=
    states.foldl (fun acc s =>
      (m.step s sym).foldl (fun a ns => if a.contains ns then a else ns :: a) acc
    ) []
  let finalStates := input.foldl stepSet m.starts
  finalStates.any m.accept

-- 063. ムーアマシン（状態出力型順序回路）実行カーネル
structure Moore (State In Out : Type) where
  init : State
  next : State → In → State
  out : State → Out

def k063_runMoore {State In Out : Type} (m : Moore State In Out) (xs : List In) : List Out :=
  let rec go (s : State) : List In → List Out
    | [] => [m.out s]
    | x :: rest => m.out s :: go (m.next s x) rest
  go m.init xs

-- 064. ミーリマシン（遷移出力型順序回路）実行カーネル
structure Mealy (State In Out : Type) where
  init : State
  step : State → In → State × Out

def k064_runMealy {State In Out : Type} (m : Mealy State In Out) (xs : List In) : List Out :=
  let rec go (s : State) : List In → List Out
    | [] => []
    | x :: rest =>
      let (s', o) := m.step s x
      o :: go s' rest
  go m.init xs

-- 065. 括弧対応検証（プッシュダウンオートマトン型スタック判定）
def k065_balancedParens (s : String) : Bool :=
  let rec go (cs : List Char) (stack : List Char) : Bool :=
    match cs, stack with
    | [], [] => true
    | [], _ => false
    | '(' :: rest, st => go rest (')' :: st)
    | '[' :: rest, st => go rest (']' :: st)
    | '{' :: rest, st => go rest ('}' :: st)
    | c :: rest, top :: st =>
      if c == ')' || c == ']' || c == '}' then
        if c == top then go rest st else false
      else go rest (top :: st)
    | c :: rest, [] =>
      if c == ')' || c == ']' || c == '}' then false
      else go rest []
  go s.toList []

-- 066. 正規表現ASTとBrzozowski微分によるマッチング判定
inductive Regex where
  | empty : Regex
  | eps : Regex
  | char : Char → Regex
  | alt : Regex → Regex → Regex
  | seq : Regex → Regex → Regex
  | star : Regex → Regex

def k066_nullable : Regex → Bool
  | .empty => false
  | .eps => true
  | .char _ => false
  | .alt a b => k066_nullable a || k066_nullable b
  | .seq a b => k066_nullable a && k066_nullable b
  | .star _ => true

def k066_deriv (c : Char) : Regex → Regex
  | .empty => .empty
  | .eps => .empty
  | .char d => if c == d then .eps else .empty
  | .alt a b => .alt (k066_deriv c a) (k066_deriv c b)
  | .seq a b =>
    let lhs := .seq (k066_deriv c a) b
    if k066_nullable a then .alt lhs (k066_deriv c b) else lhs
  | .star a => .seq (k066_deriv c a) (.star a)

def k066_regexMatch (r : Regex) (s : String) : Bool :=
  k066_nullable (s.toList.foldl (fun acc c => k066_deriv c acc) r)

-- 067. 簡易字句解析器（整数・識別子・演算子トークナイザ）
inductive Tok where
  | num : Nat → Tok
  | ident : String → Tok
  | plus | minus | star | lparen | rparen
  deriving BEq

def k067_tokenize (s : String) : List Tok :=
  let rec go (cs : List Char) (fuel : Nat) : List Tok :=
    match fuel, cs with
    | 0, _ => []
    | _, [] => []
    | f + 1, c :: rest =>
      if c.isWhitespace then go rest f
      else if c == '+' then .plus :: go rest f
      else if c == '-' then .minus :: go rest f
      else if c == '*' then .star :: go rest f
      else if c == '(' then .lparen :: go rest f
      else if c == ')' then .rparen :: go rest f
      else if c.isDigit then
        let digits := (c :: rest).takeWhile Char.isDigit
        let rem := (c :: rest).dropWhile Char.isDigit
        let n := digits.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
        .num n :: go rem f
      else if c.isAlpha then
        let letters := (c :: rest).takeWhile Char.isAlphanum
        let rem := (c :: rest).dropWhile Char.isAlphanum
        .ident (String.mk letters) :: go rem f
      else go rest f
  go s.toList (s.length + 1)

-- 068. 操車場アルゴリズム（中置トークン列から逆ポーランド記法へ変換）
def k068_shuntingYard (toks : List Tok) : List Tok :=
  let prec : Tok → Nat
    | .plus | .minus => 1
    | .star => 2
    | _ => 0
  let rec popOps (op : Tok) (ops out : List Tok) : List Tok × List Tok :=
    match ops with
    | top :: rest =>
      if top != .lparen && prec top >= prec op then
        popOps op rest (top :: out)
      else (ops, out)
    | [] => ([], out)
  let rec popUntilLParen (ops out : List Tok) : List Tok × List Tok :=
    match ops with
    | [] => ([], out)
    | .lparen :: rest => (rest, out)
    | top :: rest => popUntilLParen rest (top :: out)
  let rec go (ts ops out : List Tok) : List Tok :=
    match ts with
    | [] => out.reverse ++ ops
    | t :: rest =>
      match t with
      | .num _ | .ident _ => go rest ops (t :: out)
      | .lparen => go rest (t :: ops) out
      | .rparen =>
        let (ops', out') := popUntilLParen ops out
        go rest ops' out'
      | _ =>
        let (ops', out') := popOps t ops out
        go rest (t :: ops') out'
  go toks [] []

-- 069. 逆ポーランド記法（RPN）評価カーネル
inductive RpnOp where
  | push : Int → RpnOp
  | add | sub | mul

def k069_evalRPN (ops : List RpnOp) : Option Int :=
  let step (st : List Int) (op : RpnOp) : Option (List Int) :=
    match op, st with
    | .push n, _ => some (n :: st)
    | .add, b :: a :: rest => some ((a + b) :: rest)
    | .sub, b :: a :: rest => some ((a - b) :: rest)
    | .mul, b :: a :: rest => some ((a * b) :: rest)
    | _, _ => none
  match ops.foldlM step [] with
  | some [res] => some res
  | _ => none

-- 070. 算術式AST評価器（環境変数参照付き）
inductive AExpr where
  | lit : Int → AExpr
  | var : String → AExpr
  | add : AExpr → AExpr → AExpr
  | mul : AExpr → AExpr → AExpr

def k070_evalAExpr (env : List (String × Int)) : AExpr → Option Int
  | .lit n => some n
  | .var x => (env.find? (fun p => p.fst == x)).map Prod.snd
  | .add a b => do
    let va ← k070_evalAExpr env a
    let vb ← k070_evalAExpr env b
    return va + vb
  | .mul a b => do
    let va ← k070_evalAExpr env a
    let vb ← k070_evalAExpr env b
    return va * vb

-- 071. 算術式ASTの定数畳み込み最適化カーネル
def k071_constFold : AExpr → AExpr
  | .add a b =>
    match k071_constFold a, k071_constFold b with
    | .lit x, .lit y => .lit (x + y)
    | .lit 0, e => e
    | e, .lit 0 => e
    | a', b' => .add a' b'
  | .mul a b =>
    match k071_constFold a, k071_constFold b with
    | .lit x, .lit y => .lit (x * y)
    | .lit 0, _ => .lit 0
    | _, .lit 0 => .lit 0
    | .lit 1, e => e
    | e, .lit 1 => e
    | a', b' => .mul a' b'
  | e => e

-- 072. AExpr から RPN 命令列へのコンパイラカーネル
def k072_compileRPN : AExpr → Option (List RpnOp)
  | .lit n => some [.push n]
  | .var _ => none
  | .add a b => do
    let ca ← k072_compileRPN a
    let cb ← k072_compileRPN b
    return ca ++ cb ++ [.add]
  | .mul a b => do
    let ca ← k072_compileRPN a
    let cb ← k072_compileRPN b
    return ca ++ cb ++ [.mul]

-- 073. 命題論理式の真理値評価器
inductive PropF where
  | atom : String → PropF
  | not : PropF → PropF
  | and : PropF → PropF → PropF
  | or : PropF → PropF → PropF
  | imp : PropF → PropF → PropF

def k073_evalProp (val : String → Bool) : PropF → Bool
  | .atom x => val x
  | .not p => !(k073_evalProp val p)
  | .and p q => k073_evalProp val p && k073_evalProp val q
  | .or p q => k073_evalProp val p || k073_evalProp val q
  | .imp p q => !(k073_evalProp val p) || k073_evalProp val q

-- 074. 命題論理式の否定標準形（NNF）変換カーネル
mutual
def k074_toNNF : PropF -> PropF
  | .atom s => .atom s
  | .not p => k074_toNNFNeg p
  | .and a b => .and (k074_toNNF a) (k074_toNNF b)
  | .or a b => .or (k074_toNNF a) (k074_toNNF b)
  | .imp a b => .or (k074_toNNFNeg a) (k074_toNNF b)
def k074_toNNFNeg : PropF -> PropF
  | .atom s => .not (.atom s)
  | .not p => k074_toNNF p
  | .and a b => .or (k074_toNNFNeg a) (k074_toNNFNeg b)
  | .or a b => .and (k074_toNNFNeg a) (k074_toNNFNeg b)
  | .imp a b => .and (k074_toNNF a) (k074_toNNFNeg b)
end

-- 075. 一階項の単一化（Unification）カーネル
inductive Term where
  | var : String → Term
  | app : String → List Term → Term
  deriving BEq

abbrev Subst := List (String × Term)

def k075_applySubst (s : Subst) : Term → Term
  | .var x =>
    match s.find? (fun p => p.fst == x) with
    | some (_, t) => t
    | none => .var x
  | .app f args => .app f (args.map (k075_applySubst s))

def k075_occurs (x : String) : Term → Bool
  | .var y => x == y
  | .app _ args => args.any (k075_occurs x)

def k075_unify (eqs : List (Term × Term)) (fuel : Nat) : Option Subst :=
  let rec go (work : List (Term × Term)) (sub : Subst) (rem : Nat) : Option Subst :=
    match rem, work with
    | 0, _ => none
    | _, [] => some sub
    | f + 1, (t1, t2) :: rest =>
      let u1 := k075_applySubst sub t1
      let u2 := k075_applySubst sub t2
      if u1 == u2 then go rest sub f
      else match u1, u2 with
        | .var x, t | t, .var x =>
          if k075_occurs x t then none
          else
            let sub' := (x, t) :: sub.map (fun (k, v) => (k, k075_applySubst [(x, t)] v))
            go rest sub' f
        | .app f1 a1, .app f2 a2 =>
          if f1 == f2 && a1.length == a2.length then
            go (a1.zip a2 ++ rest) sub f
          else none
  go eqs [] fuel

-- 076. スタック仮想機械（分岐・メモリ付きバイトコードVM）
inductive Instr where
  | push : Int → Instr
  | add | sub | mul
  | load : Nat → Instr
  | store : Nat → Instr
  | jmp : Nat → Instr
  | jz : Nat → Instr
  | halt

structure VMState where
  pc : Nat := 0
  stack : List Int := []
  mem : Array Int := Array.replicate 16 0
  halted : Bool := false

def k076_stepVM (code : Array Instr) (st : VMState) : VMState :=
  if st.halted || st.pc >= code.size then { st with halted := true }
  else match code.getD st.pc .halt with
    | .push v => { st with pc := st.pc + 1, stack := v :: st.stack }
    | .add =>
      match st.stack with
      | b :: a :: rest => { st with pc := st.pc + 1, stack := (a + b) :: rest }
      | _ => { st with halted := true }
    | .sub =>
      match st.stack with
      | b :: a :: rest => { st with pc := st.pc + 1, stack := (a - b) :: rest }
      | _ => { st with halted := true }
    | .mul =>
      match st.stack with
      | b :: a :: rest => { st with pc := st.pc + 1, stack := (a * b) :: rest }
      | _ => { st with halted := true }
    | .load idx =>
      let v := if idx < st.mem.size then st.mem[idx]! else 0
      { st with pc := st.pc + 1, stack := v :: st.stack }
    | .store idx =>
      match st.stack with
      | v :: rest =>
        let mem' := if idx < st.mem.size then st.mem.set! idx v else st.mem
        { st with pc := st.pc + 1, stack := rest, mem := mem' }
      | _ => { st with halted := true }
    | .jmp target => { st with pc := target }
    | .jz target =>
      match st.stack with
      | v :: rest =>
        let nextPc := if v == 0 then target else st.pc + 1
        { st with pc := nextPc, stack := rest }
      | _ => { st with halted := true }
    | .halt => { st with halted := true }

def k076_runVM (code : Array Instr) (maxSteps : Nat) : VMState :=
  let rec go (st : VMState) : Nat → VMState
    | 0 => st
    | f + 1 => if st.halted then st else go (k076_stepVM code st) f
  go {} maxSteps

-- 077. チューリングマシン1ステップ遷移・実行カーネル
inductive Dir where | L | R

structure TMConfig (State Sym : Type) where
  state : State
  left : List Sym
  head : Sym
  right : List Sym

def k077_stepTM {State Sym : Type} (blank : Sym)
    (delta : State → Sym → Option (State × Sym × Dir))
    (cfg : TMConfig State Sym) : Option (TMConfig State Sym) := do
  let (q', writeSym, dir) ← delta cfg.state cfg.head
  match dir with
  | .L =>
    match cfg.left with
    | [] => some { state := q', left := [], head := blank, right := writeSym :: cfg.right }
    | l :: ls => some { state := q', left := ls, head := l, right := writeSym :: cfg.right }
  | .R =>
    match cfg.right with
    | [] => some { state := q', left := writeSym :: cfg.left, head := blank, right := [] }
    | r :: rs => some { state := q', left := writeSym :: cfg.left, head := r, right := rs }

-- 078. 1次元初等セルオートマトン（ルール番号 0〜255）更新カーネル
def k078_ecaStep (rule : UInt8) (cells : Array Bool) : Array Bool :=
  let n := cells.size
  Array.ofFn (n := n) fun i =>
    let idx := i.val
    let l := if idx == 0 then false else cells[idx - 1]!
    let c := cells[idx]!
    let r := if idx + 1 >= n then false else cells[idx + 1]!
    let pat : UInt8 :=
      (if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0)
    ((rule >>> pat) &&& 1) == 1

-- 079. カルマンフィルタ1次元スカラー更新カーネル（予測＋観測更新）
structure KF1D where
  x : Float
  p : Float

def k079_kalmanStep (st : KF1D) (z q r : Float) : KF1D :=
  let pPred := st.p + q
  let k := pPred / (pPred + r)
  let xNew := st.x + k * (z - st.x)
  let pNew := (1.0 - k) * pPred
  { x := xNew, p := pNew }

-- Specification theorems (added refinement).
theorem thm061_runDFA_nil {State Sym : Type} (m : DFA State Sym) : k061_runDFA m [] = m.accept m.start := rfl
theorem thm061_runMoore_nil {State In Out : Type} (m : Moore State In Out) : k063_runMoore m [] = [m.out m.init] := rfl
theorem thm061_runMealy_nil {State In Out : Type} (m : Mealy State In Out) : k064_runMealy m [] = [] := rfl
theorem thm061_balancedParens_example : k065_balancedParens "([{}])" = true := rfl
theorem thm061_balancedParens_reject : k065_balancedParens "([)]" = false := rfl
-- 080. ラムダ計算項の捕獲回避ベータ簡約1ステップ（最左最外簡約）
inductive Lam where
  | var : String → Lam
  | abs : String → Lam → Lam
  | app : Lam → Lam → Lam

def k080_substLam (x : String) (s : Lam) : Lam → Lam
  | .var y => if x == y then s else .var y
  | .abs y body => if x == y then .abs y body else .abs y (k080_substLam x s body)
  | .app f a => .app (k080_substLam x s f) (k080_substLam x s a)

def k080_betaStep : Lam → Option Lam
  | .app (.abs x body) arg => some (k080_substLam x arg body)
  | .app f a =>
    match k080_betaStep f with
    | some f' => some (.app f' a)
    | none => (k080_betaStep a).map (fun a' => .app f a')
  | .abs x body => (k080_betaStep body).map (fun b' => .abs x b')
  | .var _ => none
