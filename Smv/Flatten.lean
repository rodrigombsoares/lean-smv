import Smv.Ast

abbrev ParamEnv := List (Identifier × Expression)

def findModule (modules : List SmvModule) (name : Identifier) : Option SmvModule :=
  modules.find? (fun m => m.id == name)

def prefixComplexId (preId : Identifier) (cid : ComplexIdentifier) : ComplexIdentifier :=
  match cid with
  | .simple id => .complex (.simple preId) id
  | .complex baseCid id => .complex (prefixComplexId preId baseCid) id
