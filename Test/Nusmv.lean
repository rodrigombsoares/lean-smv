import Test.Flatten
import Smv.Nusmv

open Nusmv

def ks := Nusmv.semantics threeBitCounter

-- Create a tactic based on that simp
-- TODO: this should be moved to Smv/Nusmv.lean where these functions live
macro "check_ks" : tactic =>
  `(tactic| (
    simp [ks, Nusmv.semantics, threeBitCounter_flat, expectedFlattened,
    expectedBit, dot, KripkeStructure.empty, evalModule, evalModuleElement,
    evalAssign, evalDefine, evalVar, evalComplexIdentifier, evalExpression]
    trivial
  ))

def mkState (b2 b1 b0 : Bool): State
  | "bit0.value" => b0
  | "bit1.value" => b1
  | "bit2.value" => b2
  | "bit0.carry_out" => b0
  | "bit1.carry_out" => b0 && b1
  | "bit2.carry_out" => b2 && b1 && b0
  | _ => false

example (b2 b1 b0 : Bool) : ks.invariant (mkState b2 b1 b0) := by
  cases b2 <;> cases b1 <;> cases b0 <;> check_ks

-- Easy guard
#guard ks.variables = ["bit0.value", "bit1.value", "bit2.value"]

-- Check initial state
example : ks.initial (mkState false false false) := by
  trivial

-- Check that 001 cannot be an initial state
example : ¬ ks.initial (mkState true false false) := by
  intro ⟨ _, h2 ⟩ -- initial is a series of ∧
  dsimp [prefixComplexId, sId, rewriteExpr, evalExpression] at h2
  have h : false = true := by
    rw [← h2]
    rfl
  contradiction

-- Check 110 cannot be an initial state using simp
example : ¬ ks.initial (mkState true true false) := by
  simp [ks, Nusmv.semantics, threeBitCounter_flat, expectedFlattened,
    expectedBit, dot, KripkeStructure.empty, evalModule, evalModuleElement,
    evalAssign, evalDefine, evalVar, evalComplexIdentifier, evalExpression
  ]
  trivial

example : ks.invariant (mkState false false false) := by
  check_ks

-- Use it to check initial states
example : ¬ ks.initial (mkState true true true) := by
  check_ks

-- Use it to check transitions
example : ks.transition (mkState false false false) (mkState false false true) := by
  check_ks

example : ¬ ks.transition (mkState false false false) (mkState false true false) := by
  check_ks

example : ks.transition (mkState false false true) (mkState false true false) := by
  check_ks

example : ¬ ks.transition (mkState false true true) (mkState false true false) := by
  check_ks
