abbrev State := String → Bool

structure KripkeStructure where
  variables : List String
  invariant : State → Prop
  initial : State → Prop
  transition : State → State → Prop

def KripkeStructure.empty : KripkeStructure := {
  variables := [],
  invariant := fun _ => True,
  initial := fun _ => True,
  transition := fun _ _ => True
}
