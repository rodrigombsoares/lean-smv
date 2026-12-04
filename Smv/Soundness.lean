import Smv.Types.Ast
import Smv.Types.Trace
import Smv.Checker
import Smv.Nusmv
import Smv.Counterexample
import Smv.FSM

theorem checkTrace_sound (p : Program) (trace : Trace) :
  checkTrace (FSM.build p) trace = true → ValidCounterexample (Nusmv.semantics p) trace := by
  sorry
