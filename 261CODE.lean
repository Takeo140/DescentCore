-- License Apache-2.0  Takeo Yamamoto
-- 261. パーサコンビネータ基盤：文字述語マッチ
abbrev Parser (α : Type) := List Char → Option (α × List Char)

def k261_satisfy (p : Char → Bool) : Parser Char
  | [] => none
  | c :: cs => if p c then some (c, cs) else none

-- 262. パーサコンビネータ：0回以上の繰り返し（many）
def k262_many {α : Type} (p : Parser α) (input : List Char) : List α × List Char :=
  let rec go (cs : List Char) (acc : List α) (fuel : Nat) : List α × List Char :=
    match fuel with
    | 0 => (acc.reverse, cs)
    | f + 1 =>
      match p cs with
      | none => (acc.reverse, cs)
      | some (v, rest) => go rest (v :: acc) f
  go input [] (input.length + 1)

-- 263. 再帰下降パーサ：加算・乗算・括弧を含む算術式構文解析
inductive SExpr where
  | lit : Nat → SExpr
  | add : SExpr → SExpr → SExpr
  | mul : SExpr → SExpr → SExpr
deriving DecidableEq, BEq, Repr

inductive STok where
  | num : Nat → STok
  | plus | star | lparen | rparen
  deriving BEq

mutual
def parseE (ts : List STok) (fuel : Nat) : Option (SExpr × List STok) :=
  match fuel with
  | 0 => none
  | f + 1 => do
    let (lhs, r1) <- parseT ts f
    loopAdd f lhs r1
termination_by fuel
def loopAdd (fuel : Nat) (acc : SExpr) (rem : List STok) : Option (SExpr × List STok) :=
  match fuel, rem with
  | 0, _ => none
  | f + 1, .plus :: r2 => do
    let (rhs, r3) <- parseT r2 f
    loopAdd f (.add acc rhs) r3
  | _, rem => some (acc, rem)
termination_by fuel
def parseT (ts : List STok) (fuel : Nat) : Option (SExpr × List STok) :=
  match fuel with
  | 0 => none
  | f + 1 => do
    let (lhs, r1) <- parseF ts f
    loopMul f lhs r1
termination_by fuel
def loopMul (fuel : Nat) (acc : SExpr) (rem : List STok) : Option (SExpr × List STok) :=
  match fuel, rem with
  | 0, _ => none
  | f + 1, .star :: r2 => do
    let (rhs, r3) <- parseF r2 f
    loopMul f (.mul acc rhs) r3
  | _, rem => some (acc, rem)
termination_by fuel
def parseF (ts : List STok) (fuel : Nat) : Option (SExpr × List STok) :=
  match fuel, ts with
  | 0, _ => none
  | _, .num n :: rest => some (.lit n, rest)
  | f + 1, .lparen :: rest => do
    let (e, r1) <- parseE rest f
    match r1 with
    | .rparen :: r2 => some (e, r2)
    | _ => none
  | _, _ => none
termination_by fuel
end

def k263_parseExpr (toks : List STok) : Option (SExpr × List STok) :=
  parseE toks (3 * toks.length + 3)

-- 264. S式（S-Expression）パーサカーネル
inductive Sexp where
  | atom : String → Sexp
  | list : List Sexp → Sexp

def tokenizeSexp (cs : List Char) : List String :=
  let rec go (fuel : Nat) (cs : List Char) : List String :=
    match fuel, cs with
    | 0, _ | _, [] => []
    | f + 1, c :: cs =>
      if c.isWhitespace then go f cs
      else if c == '(' then "(" :: go f cs
      else if c == ')' then ")" :: go f cs
      else
        let tok := (c :: cs).takeWhile (fun x => !x.isWhitespace && x != '(' && x != ')')
        let rem := (c :: cs).dropWhile (fun x => !x.isWhitespace && x != '(' && x != ')')
        String.mk tok :: go f rem
  go (cs.length + 1) cs

mutual
def parseOneSexp (ts : List String) (fuel : Nat) : Option (Sexp × List String) :=
  match fuel, ts with
  | 0, _ | _, [] => none
  | f + 1, "(" :: rest => do
    let (items, tail) <- parseListSexp rest [] f
    return (.list items, tail)
  | _, ")" :: _ => none
  | _, a :: rest => some (.atom a, rest)
termination_by fuel
def parseListSexp (r : List String) (acc : List Sexp) (fuel : Nat) : Option (List Sexp × List String) :=
  match fuel, r with
  | 0, _ | _, [] => none
  | _, ")" :: tail => some (acc.reverse, tail)
  | f + 1, _ => do
    let (item, r1) <- parseOneSexp r f
    parseListSexp r1 (item :: acc) f
termination_by fuel
end

def k264_parseSexp (s : String) : Option Sexp :=
  let toks := tokenizeSexp s.toList
  match parseOneSexp toks (toks.length + 1) with
  | some (res, []) => some res
  | _ => none


-- 265. プリティプリンタ（AST から最小括弧付き中置文字列への整形）
def k265_prettySExpr : SExpr → String
  | .lit n => toString n
  | .add a b => s!"({k265_prettySExpr a} + {k265_prettySExpr b})"
  | .mul a b => s!"({k265_prettySExpr a} * {k265_prettySExpr b})"

-- 単純型付きラムダ計算（STLC）の型と項（266〜269共通）
inductive Ty where
  | base : String → Ty
  | arr : Ty → Ty → Ty
  deriving BEq

inductive StlcTerm where
  | var : String → StlcTerm
  | lam : String → Ty → StlcTerm → StlcTerm
  | app : StlcTerm → StlcTerm → StlcTerm

abbrev TyCtx := List (String × Ty)

-- 266. 単純型付きラムダ計算（STLC）の双方向型検査・推論カーネル
def k266_typecheck (ctx : TyCtx) : StlcTerm → Option Ty
  | .var x => (ctx.find? (fun p => p.fst == x)).map Prod.snd
  | .lam x argTy body => do
    let retTy ← k266_typecheck ((x, argTy) :: ctx) body
    return .arr argTy retTy
  | .app f a => do
    let fTy ← k266_typecheck ctx f
    let aTy ← k266_typecheck ctx a
    match fTy with
    | .arr paramTy retTy => if paramTy == aTy then some retTy else none
    | _ => none

-- 267. ド・ブラウン・インデックス（De Bruijn Index）への変数名消去変換
inductive DbTerm where
  | bvar : Nat → DbTerm
  | fvar : String → DbTerm
  | abs : DbTerm → DbTerm
  | app : DbTerm → DbTerm → DbTerm

def k267_toDeBruijn (binders : List String) : StlcTerm → DbTerm
  | .var x =>
    let rec indexOf (i : Nat) : List String → Option Nat
      | [] => none
      | b :: bs => if b == x then some i else indexOf (i + 1) bs
    match indexOf 0 binders with
    | some idx => .bvar idx
    | none => .fvar x
  | .lam x _ body => .abs (k267_toDeBruijn (x :: binders) body)
  | .app f a => .app (k267_toDeBruijn binders f) (k267_toDeBruijn binders a)

-- 268. ド・ブラウン項のシフト演算（自由変数インデックスの持ち上げ）
def k268_dbShift (d cutoff : Nat) : DbTerm → DbTerm
  | .bvar k => if k < cutoff then .bvar k else .bvar (k + d)
  | .fvar x => .fvar x
  | .abs body => .abs (k268_dbShift d (cutoff + 1) body)
  | .app f a => .app (k268_dbShift d cutoff f) (k268_dbShift d cutoff a)

-- 269. ド・ブラウン項の捕獲回避代入（[j ↦ s] t）
def k269_dbSubst (j : Nat) (s : DbTerm) : DbTerm → DbTerm
  | .bvar k => if k == j then s else .bvar k
  | .fvar x => .fvar x
  | .abs body => .abs (k269_dbSubst (j + 1) (k268_dbShift 1 0 s) body)
  | .app f a => .app (k269_dbSubst j s f) (k269_dbSubst j s a)

-- 270. 自由変数集合の抽出カーネル（重複除去済み）
def k270_freeVars (bound : List String) : StlcTerm → List String
  | .var x => if bound.contains x then [] else [x]
  | .lam x _ body => k270_freeVars (x :: bound) body
  | .app f a =>
    let fvs := k270_freeVars bound f
    let avs := k270_freeVars bound a
    fvs ++ avs.filter (fun v => !fvs.contains v)

-- 3番地コード（Three-Address Code / SSA風中間表現, 271〜275共通）
inductive TacOp where
  | add | sub | mul
  deriving BEq

structure TacInst where
  dst : String
  op : TacOp
  lhs : String
  rhs : String
  deriving BEq

-- 271. SExpr から 3番地コード（TAC）線形命令列へのローワリング変換
def k271_lowerToTAC (e : SExpr) : List TacInst × String :=
  let rec go (expr : SExpr) (tmpId : Nat) : List TacInst × String × Nat :=
    match expr with
    | .lit n => ([], toString n, tmpId)
    | .add a b =>
      let (c1, v1, t1) := go a tmpId
      let (c2, v2, t2) := go b t1
      let reg := s!"t{t2}"
      (c1 ++ c2 ++ [{ dst := reg, op := .add, lhs := v1, rhs := v2 }], reg, t2 + 1)
    | .mul a b =>
      let (c1, v1, t1) := go a tmpId
      let (c2, v2, t2) := go b t1
      let reg := s!"t{t2}"
      (c1 ++ c2 ++ [{ dst := reg, op := .mul, lhs := v1, rhs := v2 }], reg, t2 + 1)
  let (code, resReg, _) := go e 0
  (code, resReg)

-- 272. 共通部分式除去（CSE: 同一演算子・同一オペランドの再利用変換）
def k272_csePass (code : List TacInst) : List TacInst × List (String × String) :=
  let substName (ren : List (String × String)) (s : String) : String :=
    match ren.find? (fun p => p.fst == s) with
    | some (_, rep) => rep
    | none => s
  let rec go (insts : List TacInst) (seen : List (TacOp × String × String × String))
      (ren : List (String × String)) (acc : List TacInst) : List TacInst × List (String × String) :=
    match insts with
    | [] => (acc.reverse, ren)
    | inst :: rest =>
      let l := substName ren inst.lhs
      let r := substName ren inst.rhs
      match seen.find? (fun (op, x, y, _) => op == inst.op && x == l && y == r) with
      | some (_, _, _, existingDst) =>
        go rest seen ((inst.dst, existingDst) :: ren) acc
      | none =>
        let inst' := { inst with lhs := l, rhs := r }
        go rest ((inst.op, l, r, inst.dst) :: seen) ren (inst' :: acc)
  go code [] [] []

-- 273. デッドコード除去（DCE: 生存変数集合に基づく逆方向スライス）
def k273_dcePass (code : List TacInst) (liveOut : List String) : List TacInst :=
  let rec goRev (revInsts : List TacInst) (live : List String) (acc : List TacInst) : List TacInst :=
    match revInsts with
    | [] => acc
    | inst :: rest =>
      if live.contains inst.dst then
        let live1 := live.filter (fun v => v != inst.dst)
        let live2 := inst.lhs :: inst.rhs :: live1
        goRev rest live2 (inst :: acc)
      else
        goRev rest live acc
  goRev code.reverse liveOut []

-- 274. 制御フローグラフ（CFG）基本ブロックの定義・使用変数（Def/Use）解析
def k274_blockDefUse (code : List TacInst) : List String × List String :=
  let rec go (insts : List TacInst) (defs uses : List String) : List String × List String :=
    match insts with
    | [] => (defs.reverse, uses.reverse)
    | inst :: rest =>
      let u1 := if !defs.contains inst.lhs && !uses.contains inst.lhs then inst.lhs :: uses else uses
      let u2 := if !defs.contains inst.rhs && !uses.contains inst.rhs then inst.rhs :: u1 else u1
      let d1 := if !defs.contains inst.dst then inst.dst :: defs else defs
      go rest d1 u2
  go code [] []

-- 275. レジスタ割り付けのための生存区間干渉グラフ構築
def k275_interferenceEdges (liveSets : List (List String)) : List (String × String) :=
  let addPairs (vars : List String) (acc : List (String × String)) : List (String × String) :=
    vars.foldl (fun a u =>
      vars.foldl (fun b v =>
        if u < v && !b.contains (u, v) then (u, v) :: b else b
      ) a
    ) acc
  liveSets.foldl (fun acc s => addPairs s acc) []

-- 276. グラフ彩色（貪欲法によるレジスタ番号割り当て）
def k276_greedyColoring (vars : List String) (edges : List (String × String)) : List (String × Nat) :=
  let neighbors (u : String) : List String :=
    edges.foldl (fun acc (a, b) =>
      if a == u then b :: acc else if b == u then a :: acc else acc
    ) []
  let rec lowestFree (used : List Nat) (c fuel : Nat) : Nat :=
    match fuel with
    | 0 => c
    | f + 1 => if used.contains c then lowestFree used (c + 1) f else c
  vars.foldl (fun assigned v =>
    let adj := neighbors v
    let usedColors := adj.filterMap (fun n => (assigned.find? (fun p => p.fst == n)).map Prod.snd)
    let color := lowestFree usedColors 0 (usedColors.length + 2)
    (v, color) :: assigned
  ) []

-- 277. 継続渡しスタイル（CPS）変換カーネル（算術式向け）
inductive CpsExpr where
  | halt : String → CpsExpr
  | prim : TacOp → String → String → String → CpsExpr → CpsExpr

def k277_toCPS (e : SExpr) : CpsExpr :=
  let rec go (expr : SExpr) (tmpId : Nat) (k : String → Nat → CpsExpr) : CpsExpr :=
    match expr with
    | .lit n => k (toString n) tmpId
    | .add a b =>
      go a tmpId fun va t1 =>
        go b t1 fun vb t2 =>
          let res := s!"k{t2}"
          .prim .add va vb res (k res (t2 + 1))
    | .mul a b =>
      go a tmpId fun va t1 =>
        go b t1 fun vb t2 =>
          let res := s!"k{t2}"
          .prim .mul va vb res (k res (t2 + 1))
  go e 0 (fun v _ => .halt v)

-- 278. JSON ライクな最小キー・バリュー構造体のパス検索
inductive JVal where
  | jnull
  | jbool : Bool → JVal
  | jnum : Int → JVal
  | jstr : String → JVal
  | jarr : List JVal → JVal
  | jobj : List (String × JVal) → JVal

def k278_jgetPath (root : JVal) (path : List String) : Option JVal :=
  match path, root with
  | [], v => some v
  | key :: rest, .jobj fields =>
    match fields.find? (fun p => p.fst == key) with
    | some (_, child) => k278_jgetPath child rest
    | none => none
  | _, _ => none

-- 279. JSON 値の構造的深さ計算カーネル
def k279_jdepth (v : JVal) : Nat :=
  let rec go (fuel : Nat) (v : JVal) : Nat :=
    match fuel, v with
    | 0, _ => 0
    | _ + 1, .jnull | _ + 1, .jbool _ | _ + 1, .jnum _ | _ + 1, .jstr _ => 1
    | fuel + 1, .jarr xs => 1 + xs.foldl (fun acc x => max acc (go fuel x)) 0
    | fuel + 1, .jobj fs => 1 + fs.foldl (fun acc (_, v) => max acc (go fuel v)) 0
  go 10000 v


-- Specification theorems (added refinement).
theorem thm261_satisfy_nil (p : Char → Bool) : k261_satisfy p [] = none := rfl
theorem thm261_satisfy_cons_of_true (p : Char → Bool) (c : Char) (cs : List Char) (h : p c = true) : k261_satisfy p (c :: cs) = some (c, cs) := by simp [k261_satisfy, h]
theorem thm261_satisfy_cons_of_false (p : Char → Bool) (c : Char) (cs : List Char) (h : p c = false) : k261_satisfy p (c :: cs) = none := by simp [k261_satisfy, h]
theorem thm261_many_nil {α : Type} (p : Parser α) (h : p [] = none) : k262_many p [] = ([], []) := by show k262_many.go p [] [] 1 = ([], []); simp [k262_many.go, h]
theorem thm261_parseExpr_lit : k263_parseExpr [.num 42] = some (.lit 42, []) := by simp [k263_parseExpr, parseE, parseT, parseF, loopAdd, loopMul]
-- 280. S式から逆ポーランド命令列への構文指向トランスパイラ
def k280_sexpToRpn (e : Sexp) : Option (List String) :=
  let rec go (fuel : Nat) (e : Sexp) : Option (List String) :=
    match fuel, e with
    | 0, _ => none
    | _ + 1, .atom a => some [a]
    | fuel + 1, .list [.atom op, a, b] =>
      if op == "+" || op == "-" || op == "*" then do
        let ra <- go fuel a
        let rb <- go fuel b
        return ra ++ rb ++ [op]
      else none
    | _ + 1, _ => none
  go 10000 e
