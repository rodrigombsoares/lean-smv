import Smv.Types.Ast
import Smv.Types.Trace
import Smv.Types.Shared
import Smv.Checker
import Smv.Nusmv
import Smv.Counterexample
import Smv.FSM

theorem initial_sound (p : Program) (s : State) :
  (FSM.build p).initial s = true → (Nusmv.semantics p).initial s := by
  intro h
  unfold Nusmv.semantics
  unfold FSM.build at h
  sorry


theorem checkTransition_sound (p : Program) (trace : Trace) :
  checkTransition (FSM.build p) trace = true → ValidTransition (Nusmv.semantics p) trace := by
  sorry

theorem checkTrace_sound (p : Program) (trace : Trace) :
  checkTrace (FSM.build p) trace = true → ValidCounterexample (Nusmv.semantics p) trace := by
  intro h
  unfold ValidCounterexample
  cases trace with
  | nil =>
    unfold checkTrace at h
    dsimp at h
    contradiction
  | cons s0 tail =>
    dsimp [checkTrace] at h
    rw [Bool.and_eq_true] at h
    cases h with
    | intro l r =>
      dsimp
      constructor
      . exact initial_sound p s0 l
      . exact checkTransition_sound p (s0 :: tail) r
