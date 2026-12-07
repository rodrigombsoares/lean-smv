import Smv.Types.FSM
import Smv.Types.Ast
import Smv.Flatten
import Smv.Ast

namespace FSM

def evalExpression (e : Expression) (state : State) : Bool :=
  match e with
  | .bool b => b
  | .complexIdentifier cid => state (evalComplexIdentifier cid)
  | .not e => !evalExpression e state
  | .and e1 e2 => (evalExpression e1 state) && (evalExpression e2 state)
  | .or e1 e2 => (evalExpression e1 state) || (evalExpression e2 state)
  | .xor e1 e2 =>
    let p := evalExpression e1 state
    let q := evalExpression e2 state
    (p && !q) || (!p && q)

def evalVar (fsm : FSM) (v : Var) : FSM :=
  match v.type with
  | .bool => { fsm with variables := (fsm.variables ++ [evalComplexIdentifier v.identifier]) }
  | .moduleType (_ : ModuleTypeSpecifier) => fsm -- there should be no module types left

def evalDefine (fsm : FSM) (d : Define) : FSM :=
  let varname := evalComplexIdentifier d.identifier
  { fsm with invariant := fun state => (fsm.invariant state) && (state varname == evalExpression d.value state) }

def evalAssign (fsm : FSM) (a : Assign) : FSM :=
  match a with
  | .init (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newInit := fun state => (fsm.initial state) && (state varname == evalExpression exp state)
    { fsm with initial := newInit }
  | .next (cid : ComplexIdentifier) (exp : Expression) =>
    let varname := evalComplexIdentifier cid
    let newTrans := fun state nextState => (fsm.transition state nextState) && (nextState varname == evalExpression exp state)
    { fsm with transition := newTrans }

def evalModuleElement (fsm : FSM) (me : ModuleElement) : FSM :=
  match me with
  | .vars (vars : List Var)  => vars.foldl evalVar fsm
  | .defs (defs : List Define) => defs.foldl evalDefine fsm
  | .asgs (asgs : List Assign) => asgs.foldl evalAssign fsm
  | .spec _ => fsm -- Does not change kripke structure

def evalModule (fsm : FSM) (m : SmvModule) : FSM :=
  m.body.foldl evalModuleElement fsm

def build (p : Program) : FSM :=
  let flattenedP := flattenProgram p
  flattenedP.modules.foldl evalModule FSM.empty

end FSM
