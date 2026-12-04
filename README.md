# smv

A formally verified NuSMV counterexample trace checker written in Lean 4. Because NuSMV is implemented in C and applies complex optimizations, this project provides an independent, mathematically certified kernel that checks whether a reported counterexample trace is genuinely valid under NuSMV's formal semantics.

## The pipeline
1. **Formalize NuSMV Syntax & Semantics (`Prop`)**: Define an AST and module flattener for a core subset of NuSMV, and map programs to a mathematical `KripkeStructure` (`Nusmv.semantics`).
2. **Define Counterexample Validity (`Prop`)**: Specify the mathematical rules (`ValidCounterexample`) requiring a trace to satisfy a model's initial states, invariants, and transitions while falsifying its specification.
3. **Implement Executable Checker (`Bool`)**: Compile the flattened AST into a runnable Finite State Machine (`Nusmv.buildFSM`) and implement a computable trace validator (`checkTrace`).
4. **Prove Soundness**: Prove that for any program and trace, if the executable `Bool` checker accepts the trace, it mathematically satisfies `ValidCounterexample` under the `Prop` semantics:
   ```lean
   theorem checkTrace_sound (p : Program) (tr : Trace) :
       checkTrace p tr = true → ValidCounterexample (Nusmv.semantics p) tr
   ```

## NuSMV formalization
This repo formalizes a synchronous, boolean subset of the NuSMV language (supporting parameterized module instantiations, `VAR`, `DEFINE`, `ASSIGN` with `init`/`next`, and `SPEC`), accepting models such as:

```nusmv
MODULE main
VAR
  bit0 : counter_cell(TRUE);
  bit1 : counter_cell(bit0.carry_out);
  bit2 : counter_cell(bit1.carry_out);
SPEC
  AG AF bit2.carry_out

MODULE counter_cell(carry_in)
VAR
  value : boolean;
ASSIGN
  init(value) := FALSE;
  next(value) := value xor carry_in;
DEFINE
  carry_out := value & carry_in;
```

Trace
```
Trace Type: Counterexample 
  -> State: 1.1 <-
    bit0.value = FALSE
    bit1.value = FALSE
    bit2.value = FALSE
    bit0.carry_out = FALSE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.2 <-
    bit0.value = TRUE
    bit1.value = FALSE
    bit2.value = FALSE
    bit0.carry_out = TRUE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.3 <-
    bit0.value = FALSE
    bit1.value = TRUE
    bit2.value = FALSE
    bit0.carry_out = FALSE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.4 <-
    bit0.value = TRUE
    bit1.value = TRUE
    bit2.value = FALSE
    bit0.carry_out = TRUE
    bit1.carry_out = TRUE
    bit2.carry_out = FALSE
  -> State: 1.5 <-
    bit0.value = FALSE
    bit1.value = FALSE
    bit2.value = TRUE
    bit0.carry_out = FALSE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.6 <-
    bit0.value = TRUE
    bit1.value = FALSE
    bit2.value = TRUE
    bit0.carry_out = TRUE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.7 <-
    bit0.value = FALSE
    bit1.value = TRUE
    bit2.value = TRUE
    bit0.carry_out = FALSE
    bit1.carry_out = FALSE
    bit2.carry_out = FALSE
  -> State: 1.8 <-
    bit0.value = TRUE
    bit1.value = TRUE
    bit2.value = TRUE
    bit0.carry_out = TRUE
    bit1.carry_out = TRUE
    bit2.carry_out = TRUE
```