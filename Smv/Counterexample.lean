import Smv.Types.Kripke
import Smv.Types.Trace
import Smv.Nusmv

def FalsifiesExp (exp : Expression) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | s :: _ => ¬Nusmv.evalExpression exp s

def FalsifiesRest (P : Trace → Prop) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | s :: tail => P (s :: tail) ∨ FalsifiesRest P tail

def FalsifiesSpec (spec : CtlExp) (trace : Trace) : Prop :=
  match spec with
  | .ctlExp e => FalsifiesExp e trace
  | .agExp inner => FalsifiesRest (FalsifiesSpec inner) trace
  | .afExp e => sorry

def Falsifies (specs : List CtlExp) (trace : Trace) : Prop :=
  match specs with
  | [] => False
  | spec :: tail => FalsifiesSpec spec trace ∨ Falsifies tail trace

def ValidTransition (ks : KripkeStructure) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | [s] => ks.invariant s
  | s :: s' :: rest => ks.invariant s ∧ ks.transition s s' ∧ ValidTransition ks (s' :: rest)

def ValidTrace (ks : KripkeStructure) (trace : Trace) : Prop :=
  match trace with
  | [] => False
  | s0 :: tail => ks.initial s0 ∧ ValidTransition ks (s0 :: tail)

def ValidCounterexample (ks : KripkeStructure) (specs : List CtlExp) (trace : Trace) : Prop :=
  ValidTrace ks trace ∧ Falsifies specs trace
