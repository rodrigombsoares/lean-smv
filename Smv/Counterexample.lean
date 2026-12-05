import Smv.Types.Kripke
import Smv.Types.Trace

def ValidTransition (ks : KripkeStructure) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | [s] => ks.invariant s
  | ss :: sd :: rest => ks.invariant ss ∧ ks.transition ss sd ∧ ValidTransition ks (sd :: rest)

-- TODO: this also needs to check CTL/LTL specs once implemented
def ValidCounterexample (ks : KripkeStructure) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | s0 :: tail => ks.initial s0 ∧ ValidTransition ks (s0 :: tail)
