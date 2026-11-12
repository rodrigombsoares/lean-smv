abbrev Identifier := String

abbrev State := Identifier → Bool

structure KripkeStructure where
  variables : List Identifier
  init : State
  transition : State → State → Prop
