import Smv.Types.Ast
import Smv.Types.Kripke
import Smv.Flatten
import Smv.Ast

namespace Nusmv

def evalExpression (e : Expression) (state : State) : Prop :=
  match e with
  | .bool b => b
  | .complexIdentifier cid => state (evalComplexIdentifier cid)
  | .not e => ¬ evalExpression e state
  | .and e1 e2 => (evalExpression e1 state) ∧ (evalExpression e2 state)
  | .or e1 e2 => (evalExpression e1 state) ∨ (evalExpression e2 state)
  | .xor e1 e2 =>
    let p := evalExpression e1 state
    let q := evalExpression e2 state
    (p ∧ ¬q) ∨ (¬p ∧ q)

def evalVar (ks : KripkeStructure) (v : Var) : KripkeStructure :=
  match v.type with
  | .bool => { ks with variables := (ks.variables ++ [evalComplexIdentifier v.identifier]) }
  | .moduleType (_ : ModuleTypeSpecifier) => ks -- there should be no module types left

def evalDefine (ks : KripkeStructure) (d : Define) : KripkeStructure :=
  let varname := evalComplexIdentifier d.identifier
  { ks with invariant := fun state => (ks.invariant state) ∧ (state varname = evalExpression d.value state) }

def evalAssign (ks : KripkeStructure) (a : Assign) : KripkeStructure :=
  match a with
  | .init (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newInit := fun state => (ks.initial state) ∧ (state varname = evalExpression exp state)
    { ks with initial := newInit }
  | .next (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newTrans := fun state nextState => (ks.transition state nextState) ∧ (nextState varname = evalExpression exp state)
    { ks with transition := newTrans }

def evalModuleElement (ks : KripkeStructure) (me : ModuleElement) : KripkeStructure :=
  match me with
  | .vars (vars : List Var)  => vars.foldl evalVar ks
  | .defs (defs : List Define) => defs.foldl evalDefine ks
  | .asgs (asgs : List Assign) => asgs.foldl evalAssign ks
  | .spec _ => ks -- Does not change kripke structure

def evalModule (ks : KripkeStructure) (m : SmvModule) : KripkeStructure :=
  m.body.foldl evalModuleElement ks

protected def semantics (p : Program) : KripkeStructure :=
  let flattenedP := flattenProgram p
  flattenedP.modules.foldl evalModule KripkeStructure.empty

end Nusmv
