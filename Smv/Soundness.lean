import Smv.Types.Ast
import Smv.Types.Trace
import Smv.Types.Shared
import Smv.Checker
import Smv.Nusmv
import Smv.Counterexample
import Smv.FSM

theorem evalExpression_sound (exp : Expression) (s : State) :
  FSM.evalExpression exp s = true ↔ Nusmv.evalExpression exp s := by
  induction exp
  case bool b => trivial
  case complexIdentifier cid => trivial
  case and e1 e2 e1_ih e2_ih => simp [FSM.evalExpression, Nusmv.evalExpression, e1_ih, e2_ih]
  case or e1 e2 e1_ih e2_ih => simp [FSM.evalExpression, Nusmv.evalExpression, e1_ih, e2_ih]
  case xor e1 e2 e1_ih e2_ih =>
    simp [FSM.evalExpression, Nusmv.evalExpression]
    rw [← e1_ih, ← e2_ih]
    cases FSM.evalExpression e1 s <;> cases FSM.evalExpression e2 s <;> simp

structure Matches (fsm : FSM) (ks : KripkeStructure) : Prop where
  initial    : ∀ s, fsm.initial s = true → ks.initial s
  invariant  : ∀ s, fsm.invariant s = true → ks.invariant s
  transition : ∀ s s', fsm.transition s s' = true → ks.transition s s'

theorem step_sound {b_old b_var : Bool} {P_old : Prop} {exp : Expression} {s : State}
    (h_old : b_old = true → P_old)
    (h : (b_old && (b_var == FSM.evalExpression exp s)) = true) :
    P_old ∧ (b_var = true) = Nusmv.evalExpression exp s := by
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have ⟨h1, h2⟩ := h
  constructor
  · exact h_old h1
  · rw [h2]
    exact propext (evalExpression_sound exp s)

theorem evalModuleElement_sound (fsm : FSM) (ks : KripkeStructure) (me : ModuleElement):
  Matches fsm ks →
  Matches (fsm.evalModuleElement me) (Nusmv.evalModuleElement ks me) := by
  intro h_prev
  dsimp [FSM.evalModuleElement, Nusmv.evalModuleElement]
  cases me with
  | defs ds =>
    apply List.foldl_rel (r := Matches)
    case h =>
      exact h_prev
    case h' =>
      intro d ds fsm' ks' h_step
      dsimp [FSM.evalDefine, Nusmv.evalDefine]
      exact {
        initial    := h_step.initial
        invariant  := fun s h => step_sound (h_step.invariant s) h
        transition := h_step.transition
      }
  | vars vs =>
    simp
    apply List.foldl_rel (r := Matches)
    case h =>
      exact h_prev
    case h' =>
      intro v vs fsm' ks' h_step
      simp [FSM.evalVar, Nusmv.evalVar]
      cases v.type <;>
        exact {
          initial := h_step.initial,
          invariant := h_step.invariant,
          transition := h_step.transition
        }
  | spec sp =>
    simp
    exact h_prev
  | asgs as =>
    simp
    apply List.foldl_rel (r := Matches)
    case h => exact h_prev
    case h' =>
      intro a ah fsm' ks' h_step
      dsimp [FSM.evalAssign, Nusmv.evalAssign]
      cases a with
      | init cid exp =>
        dsimp
        exact {
          initial    := fun s h => step_sound (h_step.initial s) h
          invariant  := h_step.invariant
          transition := h_step.transition
        }
      | next cid exp =>
        exact {
          initial    := h_step.initial
          invariant  := h_step.invariant
          transition := fun s s' h => step_sound (h_step.transition s s') h
        }

theorem evalModule_sound (fsm : FSM) (m : SmvModule) (ks : KripkeStructure) :
  Matches fsm ks → Matches (fsm.evalModule m) (Nusmv.evalModule ks m) := by
  intro h_prev
  dsimp [FSM.evalModule, Nusmv.evalModule]
  apply List.foldl_rel (r := Matches)
  case h =>
    trivial
  case h' =>
    intro me mb fsm' ks' h_step
    exact evalModuleElement_sound fsm' ks' me h_step

theorem build_sound (p : Program) :
  Matches (FSM.build p) (Nusmv.semantics p) := by
  dsimp [Nusmv.semantics, FSM.build]
  apply List.foldl_rel (r := Matches)
  case h =>
    dsimp [FSM.empty, KripkeStructure.empty]
    exact {
      initial    := fun _ _ => True.intro
      invariant  := fun _ _ => True.intro
      transition := fun _ _ _ => True.intro
    }
  case h' =>
    intro m ml fsm ks
    apply evalModule_sound fsm

theorem initial_sound (p : Program) (s : State) :
  (FSM.build p).initial s = true → (Nusmv.semantics p).initial s :=
  (build_sound p).initial s

theorem invariant_sound (p : Program) (s : State) :
  (FSM.build p).invariant s = true → (Nusmv.semantics p).invariant s :=
  (build_sound p).invariant s

theorem transition_sound (p : Program) (s s' : State) :
  (FSM.build p).transition s s' = true → (Nusmv.semantics p).transition s s' :=
  (build_sound p).transition s s'

theorem checkTransition_sound (p : Program) (trace : Trace) :
  checkTransition (FSM.build p) trace = true → ValidTransition (Nusmv.semantics p) trace := by
  induction trace with
  | nil => -- simp also closes
    dsimp [checkTransition, ValidTransition]
    intro h
    contradiction
  | cons hd t ih =>
    cases t with
    | nil =>
      dsimp [checkTransition, ValidTransition]
      apply invariant_sound
    | cons hd' t =>
      dsimp [checkTransition, ValidTransition]
      intro h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h_inv, h_trans⟩, h_rest⟩ := h
      constructor
      . exact invariant_sound p hd h_inv
      . constructor
        . exact transition_sound p hd hd' h_trans
        . exact ih h_rest

theorem checkTrace_sound (p : Program) (trace : Trace) :
  checkTrace (FSM.build p) trace = true → ValidCounterexample (Nusmv.semantics p) trace := by
  intro h
  unfold ValidCounterexample
  cases trace with
  | nil =>
    unfold checkTrace at h
    dsimp at h
    contradiction
  | cons s0 tail =>
    dsimp [checkTrace] at h
    rw [Bool.and_eq_true] at h
    cases h with
    | intro l r =>
      dsimp
      constructor
      . exact initial_sound p s0 l
      . exact checkTransition_sound p (s0 :: tail) r
