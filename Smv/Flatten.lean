import Smv.Types.Ast

abbrev ParamEnv := List (Identifier × Expression)

def findModule (modules : List SmvModule) (name : Identifier) : Option SmvModule :=
  modules.find? (fun m => m.id == name)

def prefixComplexId (preCid : ComplexIdentifier) (cid : ComplexIdentifier) : ComplexIdentifier :=
  match cid with
  | .simple id => .complex preCid id
  | .complex baseCid id => .complex (prefixComplexId preCid baseCid) id

def rewriteExpr (preCid : ComplexIdentifier) (paramEnv : ParamEnv) (e : Expression) : Expression :=
  match e with
  | .bool b => .bool b
  | .complexIdentifier (.simple id) =>
      match paramEnv.lookup id with
      | some argExp => argExp
      | none => .complexIdentifier (prefixComplexId preCid (.simple id))
  | .complexIdentifier cid =>
      .complexIdentifier (prefixComplexId preCid cid)
  | .not e => .not (rewriteExpr preCid paramEnv e)
  | .and e1 e2 => .and (rewriteExpr preCid paramEnv e1) (rewriteExpr preCid paramEnv e2)
  | .or e1 e2  => .or  (rewriteExpr preCid paramEnv e1) (rewriteExpr preCid paramEnv e2)
  | .xor e1 e2 => .xor (rewriteExpr preCid paramEnv e1) (rewriteExpr preCid paramEnv e2)

def rewriteCtlExp (preCid : ComplexIdentifier) (paramEnv : ParamEnv) (c : CtlExp) : CtlExp :=
  match c with
  | .ctlExp e => .ctlExp (rewriteExpr preCid paramEnv e)
  | .agExp c' => .agExp (rewriteCtlExp preCid paramEnv c')
  | .afExp c' => .afExp (rewriteCtlExp preCid paramEnv c')

def prefixIdentifiers (e : ModuleElement) (preCid : ComplexIdentifier) (paramEnv : ParamEnv) : ModuleElement :=
  match e with
  | .vars vars =>
      .vars (vars.map (fun v => { v with identifier := prefixComplexId preCid v.identifier }))
  | .defs defs =>
      .defs (defs.map (fun d => {
        identifier := prefixComplexId preCid d.identifier,
        value := rewriteExpr preCid paramEnv d.value
      }))
  | .asgs asgs =>
      .asgs (asgs.map (fun a =>
        match a with
        | .init cid exp => .init (prefixComplexId preCid cid) (rewriteExpr preCid paramEnv exp)
        | .next cid exp => .next (prefixComplexId preCid cid) (rewriteExpr preCid paramEnv exp)
      ))
  | .spec s => .spec (rewriteCtlExp preCid paramEnv s)

def replaceModule (p: Program) (varId : ComplexIdentifier) (mt : ModuleTypeSpecifier) : List ModuleElement :=
  let varMod := findModule p.modules mt.id
  match varMod with
  | some m =>
    let paramEnv := m.params.zip mt.exps
    m.body.map (fun e => prefixIdentifiers e varId paramEnv)
  | none => []

def flattenVar (p : Program) (v : Var) : List ModuleElement :=
  match v.type with
  | .bool => [.vars [v]]
  | .moduleType mt => replaceModule p v.identifier mt

def flattenElement (p : Program) (e : ModuleElement) : List ModuleElement :=
  match e with
  | .vars vars => vars.flatMap (flattenVar p)
  | others => [others]

def flattenProgram (p : Program) : Program :=
  let mainModule := findModule p.modules "main"
  match mainModule with
  | some m =>
    { p with modules := [ { m with body := m.body.flatMap (flattenElement p) } ] }
  | none => p
