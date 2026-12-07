import Smv.Types.Kripke
import Smv.Types.Trace
import Smv.Nusmv

def FalsifiesExp (exp : Expression) (t : Trace) : Prop :=
  ¬ Nusmv.evalExpression exp t.head

def AnyTrace (P : Trace → Prop) : List Trace → Prop
  | []        => False
  | t :: rest => P t ∨ AnyTrace P rest

def AllTraces (P : Trace → Prop) : List Trace → Prop
  | []        => True
  | t :: rest => P t ∧ AllTraces P rest

def FalsifiesSpec (spec : CtlExp) (t : Trace) : Prop :=
  match spec with
  | .ctlExp e    => FalsifiesExp e t
  | .agExp inner => AnyTrace (FalsifiesSpec inner) t.suffixes
  | .afExp inner => AllTraces (FalsifiesSpec inner) t.suffixes

def Falsifies (specs : List CtlExp) (trace : Trace) : Prop :=
  match specs with
  | [] => False
  | spec :: tail => FalsifiesSpec spec trace ∨ Falsifies tail trace

def ValidTransition (ks : KripkeStructure) (path : List State) : Prop :=
  match path with
  | [] => False
  | [s] => ks.invariant s
  | s :: s' :: rest => ks.invariant s ∧ ks.transition s s' ∧ ValidTransition ks (s' :: rest)

def ValidTrace (ks : KripkeStructure) (t : Trace) : Prop :=
  ks.initial t.head ∧ ValidTransition ks t.asPath

def ValidCounterexample (ks : KripkeStructure) (specs : List CtlExp) (trace : Trace) : Prop :=
  ValidTrace ks trace ∧ Falsifies specs trace
