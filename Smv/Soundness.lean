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

theorem evalModuleElement_initial_sound (fsm : FSM) (ks : KripkeStructure) (me : ModuleElement) (s : State):
  (fsm.initial s = true → ks.initial s) →
  (fsm.evalModuleElement me).initial s = true → (Nusmv.evalModuleElement ks me).initial s := by
  intro h_prev
  dsimp [FSM.evalModuleElement, Nusmv.evalModuleElement]
  cases me with
  | defs ds =>
    apply List.foldl_rel (r := fun (fsm : FSM) (ks : KripkeStructure) => (fsm.initial s = true → ks.initial s))
    case h =>
      exact h_prev
    case h' =>
      intro d ds fsm' ks'
      dsimp [FSM.evalDefine, Nusmv.evalDefine]
      exact id
  | vars vs =>
    simp
    apply List.foldl_rel (r := fun (fsm : FSM) (ks : KripkeStructure) => (fsm.initial s = true → ks.initial s))
    case h =>
      exact h_prev
    case h' =>
      intro v vs fsm' ks' h_step
      simp [FSM.evalVar, Nusmv.evalVar]
      cases v.type <;> exact h_step
  | spec sp =>
    simp
    exact h_prev
  | asgs as =>
    simp
    apply List.foldl_rel (r := fun (fsm : FSM) (ks : KripkeStructure) => (fsm.initial s = true → ks.initial s))
    case h =>
      exact h_prev
    case h' =>
      intro a ah fsm' ks' h_step
      dsimp [FSM.evalAssign, Nusmv.evalAssign]
      cases a with
      | init cid exp =>
        dsimp
        intro h_and
        simp at h_and
        obtain ⟨h_old, h_eq⟩ := h_and
        constructor
        case init.left =>
          exact h_step h_old
        case init.right =>
          rw [h_eq]
          apply propext
          apply evalExpression_sound
      | next cid exp =>
        dsimp
        exact h_step

theorem evalModule_initial_sound (fsm : FSM) (m : SmvModule) (s : State) (ks : KripkeStructure) :
  (fsm.initial s = true → ks.initial s) → (fsm.evalModule m).initial s = true → (Nusmv.evalModule ks m).initial s := by
  intro h
  unfold Nusmv.evalModule FSM.evalModule
  apply List.foldl_rel (r := fun (fsm : FSM) (ks : KripkeStructure) => (fsm.initial s = true → ks.initial s))
  case h =>
    trivial
  case h' =>
    intro me mb fsm' ks'
    apply evalModuleElement_initial_sound

theorem initial_sound (p : Program) (s : State) :
  (FSM.build p).initial s = true → (Nusmv.semantics p).initial s := by
  unfold Nusmv.semantics FSM.build
  dsimp
  apply List.foldl_rel (r := fun (fsm : FSM) (ks : KripkeStructure) => (fsm.initial s = true → ks.initial s))
  case h =>
    dsimp [FSM.empty, KripkeStructure.empty]
    trivial
  case h' =>
    intro m ml fsm ks
    apply evalModule_initial_sound

theorem invariant_sound (p : Program) (s : State) :
  (FSM.build p).invariant s = true → (Nusmv.semantics p).invariant s := by
  sorry

theorem transition_sound (p : Program) (s s' : State) :
  (FSM.build p).transition s s' = true → (Nusmv.semantics p).transition s s' := by
  sorry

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
