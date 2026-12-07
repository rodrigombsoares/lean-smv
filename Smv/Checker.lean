import Smv.Types.FSM
import Smv.Types.Shared
import Smv.Types.Trace
import Smv.Types.Ast
import Smv.FSM

def checkFalsifiesExp (exp : Expression) (t : Trace) : Bool :=
  match t with
  | [] => false
  | s :: _ => !FSM.evalExpression exp s

def checkFalsifiesRest (f : Trace -> Bool) (t : Trace) : Bool :=
  match t with
  | [] => false
  | s :: rest => f (s :: rest) || (checkFalsifiesRest f rest)

def checkSpecFalsifies (spec : CtlExp) (t : Trace) : Bool :=
  match spec with
  | .ctlExp e => checkFalsifiesExp e t
  | .agExp inner => checkFalsifiesRest (checkSpecFalsifies inner) t
  | .afExp e => sorry

def checkFalsifies (specs : List CtlExp) (t : Trace) : Bool :=
  match specs with
  | [] => false
  | sp :: rest => checkSpecFalsifies sp t || checkFalsifies rest t

def checkTransition (fsm : FSM) (trace : Trace) : Bool :=
  match trace with
  | [] => false
  | [s] => fsm.invariant s
  | ss :: sd :: rest => fsm.invariant ss && fsm.transition ss sd && checkTransition fsm (sd :: rest)

def checkTrace (fsm : FSM) (trace : Trace) : Bool :=
  match trace with
  | [] => false
  | s0 :: tail => fsm.initial s0 && checkTransition fsm (s0 :: tail)

def checkCounterExample (fsm : FSM) (specs : List CtlExp) (trace : Trace) : Bool :=
  checkTrace fsm trace && checkFalsifies specs trace
