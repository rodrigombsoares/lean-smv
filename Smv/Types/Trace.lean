import Smv.Types.Shared

structure Trace where
  stem      :  List State
  loopHead  :  State
  loopTail  :  List State

-- Full trace like NuSMV does, including loopHead again in the end
def Trace.asPath (t : Trace) : List State :=
  t.stem ++ (t.loopHead :: t.loopTail) ++ [t.loopHead]

def Trace.head (t : Trace) : State :=
  match t.stem with
  | [] => t.loopHead
  | s :: _ => s

def stemSuffixes (stem : List State) (loopHead : State) (loopTail : List State) : List Trace :=
  match stem with
  | []        => []
  | s :: rest =>
    { stem := s :: rest, loopHead := loopHead, loopTail := loopTail } ::
      stemSuffixes rest loopHead loopTail

def loopRotations (seen : List State) (remaining : List State) : List Trace :=
  match remaining with
  | []        => []
  | h :: rest =>
    { stem := [], loopHead := h, loopTail := rest ++ seen } ::
      loopRotations (seen ++ [h]) rest

def Trace.suffixes (t : Trace) : List Trace :=
  stemSuffixes t.stem t.loopHead t.loopTail ++
    loopRotations [] (t.loopHead :: t.loopTail)
