import Smv.Ast

abbrev ParamEnv := List (Identifier × Expression)

def findModule (modules : List SmvModule) (name : Identifier) : Option SmvModule :=
  modules.find? (fun m => m.id == name)

def prefixComplexId (preCid : ComplexIdentifier) (cid : ComplexIdentifier) : ComplexIdentifier :=
  match cid with
  | .simple id => .complex preCid id
  | .complex baseCid id => .complex (prefixComplexId preCid baseCid) id

def prefixIdentifiers (e : ModuleElement) (varId : ComplexIdentifier) : ModuleElement :=
  match e with
  | .vars vars => .vars (vars.map (fun v => {v with identifier := prefixComplexId varId v.identifier}))
  | .defs defs => .defs (defs.map (fun d => {d with identifier := prefixComplexId varId d.identifier}))
  | .asgs asgs => .asgs (asgs.map (fun a =>
      match a with
      | .init cid exp => .init (prefixComplexId varId cid) exp
      | .next cid exp => .next (prefixComplexId varId cid) exp
    ))
  | .spec s => .spec s

def replaceModule (p: Program) (varId : ComplexIdentifier) (m : ModuleTypeSpecifier) : List ModuleElement :=
  let varMod := findModule p.modules m.id
  match varMod with
  | some m => m.body.map (fun e => prefixIdentifiers e varId)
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
