import Smv.Types.FSM
import Smv.Types.Shared
import Smv.Types.Trace

def checkTransition (fsm : FSM) (trace : Trace) : Bool :=
  match trace with
  | [] => false
  | [s] => fsm.invariant s
  | ss :: sd :: rest => fsm.invariant ss && fsm.transition ss sd && checkTransition fsm (sd :: rest)

-- TODO: this also needs to check CTL/LTL specs once implemented
def checkTrace (fsm : FSM) (trace : Trace) : Bool :=
  match trace with
  | [] => false
  | s0 :: tail => fsm.initial s0 && checkTransition fsm (s0 :: tail)
