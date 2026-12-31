-- License Apache-2.0  Takeo Yamamoto
-- 正規表現 AST 定義（461〜465共通）
inductive Regex (α : Type) where
  | empty : Regex α                       -- ∅
  | eps : Regex α                         -- ε
  | char : α → Regex α                    -- 文字 a
  | alt : Regex α → Regex α → Regex α     -- r1 + r2
  | seq : Regex α → Regex α → Regex α     -- r1 · r2
  | star : Regex α → Regex α              -- r*
  deriving BEq, DecidableEq, Repr

-- 461. 正規表現の空語受理判定（Nullable: ε ∈ L(r)）
def k461_regexNullable {α : Type} : Regex α → Bool
  | .empty => false
  | .eps => true
  | .char _ => false
  | .alt r1 r2 => k461_regexNullable r1 || k461_regexNullable r2
  | .seq r1 r2 => k461_regexNullable r1 && k461_regexNullable r2
  | .star _ => true

-- 462. 正規表現の代数的簡約（Smart Constructors: ∅・ε 消去）
def k462_regexSimplify {α : Type} [BEq α] : Regex α → Regex α
  | .alt r1 r2 =>
    let s1 := k462_regexSimplify r1
    let s2 := k462_regexSimplify r2
    match s1, s2 with
    | .empty, _ => s2
    | _, .empty => s1
    | _, _ => if s1 == s2 then s1 else .alt s1 s2
  | .seq r1 r2 =>
    let s1 := k462_regexSimplify r1
    let s2 := k462_regexSimplify r2
    match s1, s2 with
    | .empty, _ | _, .empty => .empty
    | .eps, _ => s2
    | _, .eps => s1
    | _, _ => .seq s1 s2
  | .star r =>
    match k462_regexSimplify r with
    | .empty | .eps => .eps
    | .star inner => .star inner
    | s => .star s
  | other => other

-- 463. ブルゾゾフスキ微分（Brzozowski Derivative: ∂_a r = { w | aw ∈ L(r) }）
def k463_brzozowskiDeriv {α : Type} [BEq α] (a : α) : Regex α → Regex α
  | .empty => .empty
  | .eps => .empty
  | .char c => if c == a then .eps else .empty
  | .alt r1 r2 => k462_regexSimplify (.alt (k463_brzozowskiDeriv a r1) (k463_brzozowskiDeriv a r2))
  | .seq r1 r2 =>
    let d1 := k462_regexSimplify (.seq (k463_brzozowskiDeriv a r1) r2)
    if k461_regexNullable r1 then
      k462_regexSimplify (.alt d1 (k463_brzozowskiDeriv a r2))
    else d1
  | .star r =>
    k462_regexSimplify (.seq (k463_brzozowskiDeriv a r) (.star r))

-- 464. ブルゾゾフスキ微分による線形時間正規表現マッチングエンジン
def k464_regexMatch {α : Type} [BEq α] (r : Regex α) (w : List α) : Bool :=
  let finalRegex := w.foldl (fun acc ch => k463_brzozowskiDeriv ch acc) (k462_regexSimplify r)
  k461_regexNullable finalRegex

-- 465. 正規表現の言語空性判定（L(r) = ∅ か否か）
def k465_regexIsEmpty {α : Type} : Regex α → Bool
  | .empty => true
  | .eps => false
  | .char _ => false
  | .alt r1 r2 => k465_regexIsEmpty r1 && k465_regexIsEmpty r2
  | .seq r1 r2 => k465_regexIsEmpty r1 || k465_regexIsEmpty r2
  | .star _ => false

-- 466. ε-NFA の ε閉包（Epsilon Closure）到達可能状態集合計算
structure EpsNFA where
  numStates : Nat
  epsEdges : List (Nat × Nat)
  charEdges : List (Nat × Char × Nat)
  start : Nat
  accepts : List Nat

def k466_epsilonClosure (nfa : EpsNFA) (initStates : List Nat) : List Nat :=
  let rec bfs (queue visited : List Nat) (fuel : Nat) : List Nat :=
    match fuel, queue with
    | 0, _ | _, [] => (visited.mergeSort (· ≤ ·)).eraseDups
    | f + 1, q :: qs =>
      let nexts := nfa.epsEdges.filterMap fun (u, v) =>
        if u == q && !visited.contains v && !qs.contains v then some v else none
      bfs (qs ++ nexts) (nexts ++ visited) f
  let uniqInit := (initStates.mergeSort (· ≤ ·)).eraseDups
  bfs uniqInit uniqInit (nfa.numStates * nfa.numStates + 16)

-- 467. ε-NFA の部分集合構成法（Subset Construction: 1文字遷移ステップ）
def k467_nfaMove (nfa : EpsNFA) (states : List Nat) (ch : Char) : List Nat :=
  let moved := nfa.charEdges.filterMap fun (u, c, v) =>
    if states.contains u && c == ch then some v else none
  k466_epsilonClosure nfa moved

-- 468. ε-NFA 文字列受理判定カーネル
def k468_nfaAccepts (nfa : EpsNFA) (input : List Char) : Bool :=
  let s0 := k466_epsilonClosure nfa [nfa.start]
  let sFinal := input.foldl (fun st ch => k467_nfaMove nfa st ch) s0
  sFinal.any fun s => nfa.accepts.contains s

-- 469. DFA の到達可能状態集合の抽出（BFS reachability）
structure SimpleDFA where
  numStates : Nat
  alphabet : List Char
  trans : Nat → Char → Nat
  start : Nat
  accepts : List Nat

def k469_dfaReachable (dfa : SimpleDFA) : List Nat :=
  let rec bfs (queue visited : List Nat) (fuel : Nat) : List Nat :=
    match fuel, queue with
    | 0, _ | _, [] => (visited.mergeSort (· ≤ ·)).eraseDups
    | f + 1, q :: qs =>
      let nexts := dfa.alphabet.filterMap fun c =>
        let nxt := dfa.trans q c
        if !visited.contains nxt && !qs.contains nxt then some nxt else none
      bfs (qs ++ nexts) (nexts ++ visited) f
  bfs [dfa.start] [dfa.start] (dfa.numStates + 4)

-- 470. DFA の補集合構成（Complement DFA: 受理状態と非受理状態の反転）
def k470_dfaComplement (dfa : SimpleDFA) : SimpleDFA :=
  let newAccepts := (List.range dfa.numStates).filter fun s => !dfa.accepts.contains s
  { dfa with accepts := newAccepts }

-- 471. 直積オートマトン構成（Product Construction: 2つの DFA の積集合 L1 ∩ L2）
def k471_dfaIntersect (d1 d2 : SimpleDFA) : SimpleDFA :=
  let n2 := max 1 d2.numStates
  let enc (s1 s2 : Nat) : Nat := s1 * n2 + s2
  let dec (s : Nat) : Nat × Nat := (s / n2, s % n2)
  let newAccepts := Id.run do
    let mut acc : List Nat := []
    for s1 in d1.accepts do
      for s2 in d2.accepts do
        acc := enc s1 s2 :: acc
    return acc.reverse
  { numStates := d1.numStates * n2
    alphabet := d1.alphabet
    trans := fun s c =>
      let (s1, s2) := dec s
      enc (d1.trans s1 c) (d2.trans s2 c)
    start := enc d1.start d2.start
    accepts := newAccepts }

-- 472. 文脈自由文法（CFG）の生成可能記号（Generating Symbols）不動点計算
inductive CfgSym where
  | term : Char → CfgSym
  | nonTerm : Nat → CfgSym
  deriving BEq, DecidableEq, Repr

structure CfgRule where
  lhs : Nat
  rhs : List CfgSym
  deriving BEq, Repr

def k472_cfgGeneratingSymbols (rules : List CfgRule) : List Nat :=
  let rec fixpoint (gen : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => (gen.mergeSort (· ≤ ·)).eraseDups
    | f + 1 =>
      let newlyGen := rules.filterMap fun r =>
        let ok := r.rhs.all fun
          | .term _ => true
          | .nonTerm nt => gen.contains nt
        if ok && !gen.contains r.lhs then some r.lhs else none
      if newlyGen.isEmpty then (gen.mergeSort (· ≤ ·)).eraseDups
      else fixpoint (newlyGen ++ gen) f
  fixpoint [] (rules.length + 4)

-- 473. 文脈自由文法（CFG）の空語導出可能非終端記号（Nullable Non-terminals: A ⇒* ε）
def k473_cfgNullableSymbols (rules : List CfgRule) : List Nat :=
  let rec fixpoint (nul : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => (nul.mergeSort (· ≤ ·)).eraseDups
    | f + 1 =>
      let newlyNul := rules.filterMap fun r =>
        let allNul := r.rhs.all fun
          | .term _ => false
          | .nonTerm nt => nul.contains nt
        if allNul && !nul.contains r.lhs then some r.lhs else none
      if newlyNul.isEmpty then (nul.mergeSort (· ≤ ·)).eraseDups
      else fixpoint (newlyNul ++ nul) f
  fixpoint [] (rules.length + 4)

-- 474. 文脈自由文法（CFG）の到達可能記号（Reachable Symbols）抽出
def k474_cfgReachableSymbols (startSym : Nat) (rules : List CfgRule) : List Nat :=
  let rec bfs (queue visited : List Nat) (fuel : Nat) : List Nat :=
    match fuel, queue with
    | 0, _ | _, [] => (visited.mergeSort (· ≤ ·)).eraseDups
    | f + 1, nt :: rest =>
      let nexts := rules.foldl (fun acc r =>
        if r.lhs == nt then
          r.rhs.foldl (fun a sym =>
            match sym with
            | .term _ => a
            | .nonTerm x => if !visited.contains x && !rest.contains x && !a.contains x then x :: a else a
          ) acc
        else acc) []
      bfs (rest ++ nexts) (nexts ++ visited) f
  bfs [startSym] [startSym] (rules.length * 4 + 16)

-- 475. チョムスキー標準形（CNF）構文解析アルゴリズム（CYK法: Cocke-Younger-Kasami）
structure CnfGrammar where
  startSym : Nat
  binaryRules : List (Nat × Nat × Nat) -- A -> B C
  unitRules : List (Nat × Char)        -- A -> a

def k475_cykParse (g : CnfGrammar) (w : Array Char) : Bool :=
  let n := w.size
  if n == 0 then false
  else Id.run do
    -- table[len - 1][i] = 長さ len, 開始位置 i の部分文字列を導出する非終端記号リスト
    let mut table := Array.replicate n (Array.replicate n ([] : List Nat))
    for i in [0:n] do
      let ch := w[i]!
      let nts := g.unitRules.filterMap fun (a, c) => if c == ch then some a else none
      table := table.setIfInBounds 0 (table[0]!.setIfInBounds i (nts.mergeSort (· ≤ ·)).eraseDups)
    for len in [2:n + 1] do
      for i in [0:n - len + 1] do
        let mut cell : List Nat := []
        for split in [1:len] do
          let leftNTs := table[split - 1]![i]!
          let rightNTs := table[len - split - 1]![i + split]!
          for (a, b, c) in g.binaryRules do
            if leftNTs.contains b && rightNTs.contains c && !cell.contains a then
              cell := a :: cell
        table := table.setIfInBounds (len - 1) ((table.getD (len - 1) #[]).setIfInBounds i cell)
    return table[n - 1]![0]!.contains g.startSym

-- 476. FIRST 集合（文脈自由文法の先頭終端記号集合）計算カーネル
def k476_cfgFirstSets (rules : List CfgRule) : List (Nat × List Char) :=
  let nullable := k473_cfgNullableSymbols rules
  let getFirst (tbl : List (Nat × List Char)) (nt : Nat) : List Char :=
    match tbl.find? (fun p => p.1 == nt) with
    | some (_, cs) => cs
    | none => []
  let rec seqFirst (tbl : List (Nat × List Char)) : List CfgSym → List Char
    | [] => []
    | .term c :: _ => [c]
    | .nonTerm nt :: rest =>
      let f1 := getFirst tbl nt
      if nullable.contains nt then
        ((f1 ++ seqFirst tbl rest).mergeSort (· ≤ ·)).eraseDups
      else f1
  let nonTerms := (rules.map (·.lhs)).eraseDups
  let initTbl := nonTerms.map fun nt => (nt, [])
  let rec fixpoint (tbl : List (Nat × List Char)) (fuel : Nat) : List (Nat × List Char) :=
    match fuel with
    | 0 => tbl
    | f + 1 =>
      let tbl' := nonTerms.map fun nt =>
        let cur := getFirst tbl nt
        let added := rules.foldl (fun acc r =>
          if r.lhs == nt then acc ++ seqFirst tbl r.rhs else acc) cur
        (nt, (added.mergeSort (· ≤ ·)).eraseDups)
      if tbl' == tbl then tbl else fixpoint tbl' f
  fixpoint initTbl (rules.length * 4 + 8)

-- 477. 決定性プッシュダウンオートマトン（DPDA）実行カーネル
structure DpdaTrans where
  state : Nat
  inputChar : Option Char -- none なら ε 遷移
  stackTop : Nat
  nextState : Nat
  pushSyms : List Nat     -- 先頭が新しいスタックトップ

structure SimpleDPDA where
  transitions : List DpdaTrans
  startState : Nat
  startStack : Nat
  acceptStates : List Nat

def k477_runDPDA (dpda : SimpleDPDA) (input : List Char) : Bool :=
  let rec step (st : Nat) (inp : List Char) (stk : List Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 =>
      match stk with
      | [] => inp.isEmpty && dpda.acceptStates.contains st
      | top :: restStk =>
        -- 1. 消費遷移（入力文字あり）を優先探索
        let charMatch := match inp with
          | [] => none
          | c :: cs =>
            dpda.transitions.find? (fun (t : DpdaTrans) =>
              t.state == st && t.inputChar == some c && t.stackTop == top) |>.map (fun (t : DpdaTrans) => (t, cs))
        match charMatch with
        | some (t, cs) => step t.nextState cs (t.pushSyms ++ restStk) f
        | none =>
          -- 2. ε 遷移を探索
          match dpda.transitions.find? (fun (t : DpdaTrans) =>
            t.state == st && t.inputChar == none && t.stackTop == top) with
          | some t => step t.nextState inp (t.pushSyms ++ restStk) f
          | none => inp.isEmpty && dpda.acceptStates.contains st
  step dpda.startState input [dpda.startStack] (input.length * 8 + 64)

-- 478. カッコ列の一般化バランス検証（マルチ括弧 Dyck 言語認識カーネル）
def k478_isBalancedDyck (pairs : List (Char × Char)) (s : List Char) : Bool :=
  let rec go (stk : List Char) : List Char → Bool
    | [] => stk.isEmpty
    | c :: cs =>
      match pairs.find? (fun p => p.1 == c) with
      | some (_, closeCh) => go (closeCh :: stk) cs
      | none =>
        let isClose := pairs.any (fun p => p.2 == c)
        if isClose then
          match stk with
          | expected :: rest => if expected == c then go rest cs else false
          | [] => false
        else go stk cs
  go [] s

-- 479. 文字列の最小周期（ボーダ配列 / KMP Prefix Function による周期長計算）
def k479_kmpPrefixTable (pat : Array Char) : Array Nat :=
  let n := pat.size
  if n == 0 then #[]
  else Id.run do
    let mut pi := Array.replicate n 0
    let mut j := 0
    for i in [1:n] do
      while j > 0 && pat[i]! != pat[j]! do
        j := pi[j - 1]!
      if pat[i]! == pat[j]! then
        j := j + 1
      pi := pi.setIfInBounds i j
    return pi

-- Specification theorems (added refinement).
theorem thm461_regexNullable_star {α : Type} (r : Regex α) : k461_regexNullable (.star r) = true := rfl
theorem thm461_regexNullable_seq {α : Type} (r1 r2 : Regex α) : k461_regexNullable (.seq r1 r2) = (k461_regexNullable r1 && k461_regexNullable r2) := rfl
theorem thm461_regexNullable_alt {α : Type} (r1 r2 : Regex α) : k461_regexNullable (.alt r1 r2) = (k461_regexNullable r1 || k461_regexNullable r2) := rfl
theorem thm461_regexSimplify_empty {α : Type} [BEq α] : k462_regexSimplify (Regex.empty : Regex α) = .empty := rfl
theorem thm461_regexMatch_eps_nil {α : Type} [BEq α] : k464_regexMatch (Regex.eps : Regex α) [] = true := rfl
-- 480. リンドン分解（Lyndon Factorization: Duval アルゴリズムによる辞書順極小語分解）
def k480_duvalLyndonFactorization (s : Array Char) : List (Array Char) :=
  let n := s.size
  Id.run do
    let mut i := 0
    let mut factors : List (Array Char) := []
    while i < n do
      let mut j := i + 1
      let mut k := i
      while j < n && s[k]! ≤ s[j]! do
        if s[k]! < s[j]! then
          k := i
        else
          k := k + 1
        j := j + 1
      let period := j - k
      while i ≤ k do
        let slice := Array.ofFn (n := period) fun idx => s[i + idx.val]!
        factors := slice :: factors
        i := i + period
    return factors.reverse
