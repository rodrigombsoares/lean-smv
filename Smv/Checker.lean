import Smv.Types.FSM
import Smv.Types.Shared
import Smv.Types.Trace
import Smv.Types.Ast
import Smv.FSM

def checkFalsifiesExp (exp : Expression) (t : Trace) : Bool :=
  !FSM.evalExpression exp t.head

def checkAnyTrace (f : Trace → Bool) : List Trace → Bool
  | []        => false
  | t :: rest => f t || checkAnyTrace f rest

def checkAllTraces (f : Trace → Bool) : List Trace → Bool
  | []        => true
  | t :: rest => f t && checkAllTraces f rest

def checkSpecFalsifies (spec : CtlExp) (t : Trace) : Bool :=
  match spec with
  | .ctlExp e    => checkFalsifiesExp e t
  | .agExp inner => checkAnyTrace (checkSpecFalsifies inner) t.suffixes
  | .afExp inner => checkAllTraces (checkSpecFalsifies inner) t.suffixes

def checkFalsifies (specs : List CtlExp) (t : Trace) : Bool :=
  match specs with
  | [] => false
  | sp :: rest => checkSpecFalsifies sp t || checkFalsifies rest t

def checkTransition (fsm : FSM) (path : List State) : Bool :=
  match path with
  | [] => false
  | [s] => fsm.invariant s
  | ss :: sd :: rest => fsm.invariant ss && fsm.transition ss sd && checkTransition fsm (sd :: rest)

def checkTrace (fsm : FSM) (t : Trace) : Bool :=
  fsm.initial t.head && checkTransition fsm t.asPath

def checkCounterExample (fsm : FSM) (specs : List CtlExp) (trace : Trace) : Bool :=
  checkTrace fsm trace && checkFalsifies specs trace
