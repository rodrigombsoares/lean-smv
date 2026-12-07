abbrev Identifier := String

inductive ComplexIdentifier where
  | simple (id : Identifier) : ComplexIdentifier
  | complex (cid : ComplexIdentifier) (id : Identifier) : ComplexIdentifier
  deriving Repr, DecidableEq, BEq

inductive Expression where
  | bool (b : Bool) : Expression
  | complexIdentifier (cid : ComplexIdentifier) : Expression
  | not (e : Expression) : Expression
  | and (e1 e2 : Expression) : Expression
  | or (e1 e2 : Expression) : Expression
  | xor (e1 e2 : Expression) : Expression
  deriving Repr, DecidableEq, BEq

structure ModuleTypeSpecifier where
  id : Identifier
  exps : List Expression
  deriving Repr, DecidableEq, BEq

inductive TypeSpecifier where
  | bool : TypeSpecifier
  | moduleType (m : ModuleTypeSpecifier) : TypeSpecifier
  deriving Repr, DecidableEq, BEq

structure Var where
  identifier : ComplexIdentifier
  type : TypeSpecifier
  deriving Repr, DecidableEq, BEq

structure Define where
  identifier : ComplexIdentifier
  value : Expression
  deriving Repr, DecidableEq, BEq

inductive Assign where
  | init (cid : ComplexIdentifier) (exp : Expression) : Assign
  | next (cid : ComplexIdentifier) (exp : Expression) : Assign
  deriving Repr, DecidableEq, BEq

inductive CtlExp where
  | ctlExp (e : Expression) : CtlExp
  | agExp (e : CtlExp) : CtlExp
  | afExp (e : CtlExp) : CtlExp
  deriving Repr, DecidableEq, BEq

inductive ModuleElement where
  | vars (vars : List Var) : ModuleElement
  | defs (defs : List Define) : ModuleElement
  | asgs (asgs : List Assign) : ModuleElement
  | spec (specs : CtlExp) : ModuleElement
  deriving Repr, DecidableEq, BEq

structure SmvModule where
  id : Identifier
  params : List Identifier
  body : List ModuleElement
  deriving Repr, DecidableEq, BEq

structure Program where
  modules : List SmvModule
  deriving Repr, DecidableEq, BEq
