/-
  Test file generate by AI using the 3-bit counter example
-/
import Smv.Types.Ast
import Smv.Flatten

-- Tiny shorthands to keep test ASTs readable
def sId (name : String) : ComplexIdentifier := .simple name
def dot (a b : String) : ComplexIdentifier := .complex (.simple a) b

def threeBitCounter : Program := {
  modules := [
    {
      id := "main"
      params := []
      body := [
        .vars [
          { identifier := sId "bit0", type := .moduleType { id := "counter_cell", exps := [.bool true] } },
          { identifier := sId "bit1", type := .moduleType { id := "counter_cell", exps := [.complexIdentifier (dot "bit0" "carry_out")] } },
          { identifier := sId "bit2", type := .moduleType { id := "counter_cell", exps := [.complexIdentifier (dot "bit1" "carry_out")] } }
        ],
        .spec (.agExp (.afExp (.ctlExp (.complexIdentifier (dot "bit2" "carry_out")))))
      ]
    },
    {
      id := "counter_cell"
      params := ["carry_in"]
      body := [
        .vars [
          { identifier := sId "value", type := .bool }
        ],
        .asgs [
          .init (sId "value") (.bool false),
          .next (sId "value") (.xor (.complexIdentifier (sId "value")) (.complexIdentifier (sId "carry_in")))
        ],
        .defs [
          { identifier := sId "carry_out", value := .and (.complexIdentifier (sId "value")) (.complexIdentifier (sId "carry_in")) }
        ]
      ]
    }
  ]
}

def expectedBit (bitName : String) (carryIn : Expression) : List ModuleElement := [
  .vars [
    { identifier := dot bitName "value", type := .bool }
  ],
  .asgs [
    .init (dot bitName "value") (.bool false),
    .next (dot bitName "value") (.xor (.complexIdentifier (dot bitName "value")) carryIn)
  ],
  .defs [
    { identifier := dot bitName "carry_out", value := .and (.complexIdentifier (dot bitName "value")) carryIn }
  ]
]

def expectedFlattened : Program := {
  modules := [{
    id := "main"
    params := []
    body :=
      expectedBit "bit0" (.bool true) ++
      expectedBit "bit1" (.complexIdentifier (dot "bit0" "carry_out")) ++
      expectedBit "bit2" (.complexIdentifier (dot "bit1" "carry_out")) ++
      [.spec (.agExp (.afExp (.ctlExp (.complexIdentifier (dot "bit2" "carry_out")))))]
  }]
}

#eval flattenProgram threeBitCounter
#guard flattenProgram threeBitCounter == expectedFlattened
theorem threeBitCounter_flat : flattenProgram threeBitCounter = expectedFlattened := by
  decide
