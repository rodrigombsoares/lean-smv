import Smv.Kripke
import Smv.Ast

def evalComplexIdentifier (cid : ComplexIdentifier) : String :=
  match cid with
  | ComplexIdentifier.simple name => name
  | ComplexIdentifier.complex cid sid => s!"{evalComplexIdentifier cid}.{sid}"

def evalExpression (e : Expression) (state : State) : Prop :=
  match e with
  | Expression.bool b => b
  | Expression.complexIdentifier cid => state (evalComplexIdentifier cid)
  | Expression.and e1 e2 => (evalExpression e1 state) ∧ (evalExpression e2 state)
  | Expression.or e1 e2 => (evalExpression e1 state) ∨ (evalExpression e2 state)
  | Expression.xor e1 e2 =>
    let p := evalExpression e1 state
    let q := evalExpression e2 state
    (p ∧ ¬q) ∨ (¬p ∧ q)

def evalVar (ks : KripkeStructure) (v : Var) : KripkeStructure :=
  match v.type with
  | TypeSpecifier.bool => { ks with variables := (ks.variables ++ [v.identifier]) }
  | TypeSpecifier.moduleType (m : ModuleTypeSpecifier) => ks

def evalDefine (ks : KripkeStructure) (d : Define) : KripkeStructure :=
  { ks with invariant := fun state => (ks.invariant state) ∧ (evalExpression d.value state) }

def evalAssign (ks : KripkeStructure) (a : Assign) : KripkeStructure :=
  match a with
  | Assign.init (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newInit := fun state => (ks.initial state) ∧ (state varname = evalExpression exp state)
    { ks with initial := newInit }
  | Assign.next (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newTrans := fun state nextState => (ks.transition state nextState) ∧ (nextState varname = evalExpression exp state)
    { ks with transition := newTrans }

def evalModuleElement (ks : KripkeStructure) (me : ModuleElement) : KripkeStructure :=
  match me with
  | ModuleElement.vars (vars : List Var)  => vars.foldl evalVar ks
  | ModuleElement.defs (defs : List Define) => defs.foldl evalDefine ks
  | ModuleElement.asgs (asgs : List Assign) => asgs.foldl evalAssign ks
  | ModuleElement.spec _ => ks -- Does not change kripke structure

def evalModule (ks : KripkeStructure) (m : SmvModule) : KripkeStructure :=
  m.body.foldl evalModuleElement ks

def evalNusmv (p : Program) : KripkeStructure :=
  p.modules.foldl evalModule KripkeStructure.empty
