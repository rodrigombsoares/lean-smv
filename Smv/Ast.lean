abbrev Identifier := String

inductive ComplexIdentifier where
  | simple (id : Identifier) : ComplexIdentifier
  | complex (cid : ComplexIdentifier) (id : Identifier) : ComplexIdentifier

inductive Expression where
  | bool (b : Bool) : Expression
  | complexIdentifier (cid : ComplexIdentifier) : Expression
  | and (e1 e2 : Expression) : Expression
  | or (e1 e2 : Expression) : Expression
  | xor (e1 e2 : Expression) : Expression

structure ModuleTypeSpecifier where
  id : Identifier
  exps : List Expression

inductive TypeSpecifier where
  | bool : TypeSpecifier
  | moduleType (m : ModuleTypeSpecifier) : TypeSpecifier

structure Var where
  identifier : Identifier
  type : TypeSpecifier

structure Define where
  identifier : Identifier
  value : Expression

inductive Assign where
  | init (cid : ComplexIdentifier) (value : Expression) : Assign
  | next (cid : ComplexIdentifier) (value : Expression) : Assign

inductive CtlExp where
  | ctlExp (e : Expression) : CtlExp
  | agExp (e : CtlExp) : CtlExp
  | afExp (e : CtlExp) : CtlExp

inductive ModuleElement where
  | vars (vars : List Var) : ModuleElement
  | defs (defs : List Define) : ModuleElement
  | asgs (asgs : List Assign) : ModuleElement
  | spec (specs : CtlExp) : ModuleElement

abbrev ModuleBody := List ModuleElement

structure SmvModule where
  id : Identifier
  params : List Identifier
  body : ModuleBody

structure Program where
  modules : List SmvModule
