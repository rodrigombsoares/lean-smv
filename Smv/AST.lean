import Smv.Types.Ast

def evalComplexIdentifier (cid : ComplexIdentifier) : String :=
  match cid with
  | .simple name => name
  | .complex cid sid => s!"{evalComplexIdentifier cid}.{sid}"
