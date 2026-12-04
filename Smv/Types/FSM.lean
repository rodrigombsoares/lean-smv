import Smv.Types.Shared

/--
  Finite State Machine (FSM) is a runnable Kripke structure
  it evaluates to Boolean instead of Prop
--/
structure FSM where
  variables : List String
  invariant : State → Bool
  initial : State → Bool
  transition : State → State → Bool

def FSM.empty : FSM := {
  variables := [],
  invariant := fun _ => true,
  initial := fun _ => true,
  transition := fun _ _ => true
}
