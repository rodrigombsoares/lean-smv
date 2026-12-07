import Smv.Flatten

def extractSpecs (p : Program) : List CtlExp :=
  let flatP := flattenProgram p
  flatP.modules.flatMap fun m =>
    m.body.filterMap fun me =>
      match me with
      | .spec s => some s
      | _ => none
