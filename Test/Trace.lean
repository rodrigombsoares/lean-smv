import Test.Flatten
import Smv.Types.Trace
import Smv.FSM
import Smv.Checker
import Smv.Nusmv
import Smv.Counterexample
import Smv.Soundness
import Smv.Specs

/--
  AI generated examples
-/
private def mkState (b0 b1 b2 c0 c1 c2 : Bool) : State := fun
  | "bit0.value"     => b0
  | "bit1.value"     => b1
  | "bit2.value"     => b2
  | "bit0.carry_out" => c0
  | "bit1.carry_out" => c1
  | "bit2.carry_out" => c2
  | _                => false

def counterTrace : Trace := {
  stem     := []
  loopHead := mkState false false false false false false  -- State 1.1
  loopTail := [
    mkState true  false false true  false false,           -- State 1.2
    mkState false true  false false false false,           -- State 1.3
    mkState true  true  false true  true  false,           -- State 1.4
    mkState false false true  false false false,           -- State 1.5
    mkState true  false true  true  false false,           -- State 1.6
    mkState false true  true  false false false,           -- State 1.7
    mkState true  true  true  true  true  true             -- State 1.8
  ]
}

def fsm := FSM.build threeBitCounter

-- Specs (using your AST constructors)
def bit2Carry : Expression :=
  .complexIdentifier (.complex (.simple "bit2") "carry_out")

def specAGAF : CtlExp := .agExp (.afExp (.ctlExp bit2Carry))  -- AG AF bit2.carry_out (HOLDS)
def specAG   : CtlExp := .agExp (.ctlExp bit2Carry)          -- AG bit2.carry_out    (FALSE)
def specAF0  : CtlExp := .afExp (.ctlExp (.bool false))      -- AF FALSE             (FALSE)

-- Good trace tests
#guard checkTrace fsm counterTrace == true
#guard checkCounterExample fsm [specAGAF] counterTrace == false  -- spec holds, so NOT a counterexample
#guard checkCounterExample fsm [specAG]   counterTrace == true   -- fails at State 1.1 (000)
#guard checkCounterExample fsm [specAF0]  counterTrace == true   -- false on every state of the loop

/--
  Human
-/
theorem counter_trace_valid :
    ValidCounterexample (Nusmv.semantics threeBitCounter) (extractSpecs threeBitCounter) counterTrace :=
  checkCounterExample_sound threeBitCounter (extractSpecs threeBitCounter) counterTrace (by decide)
