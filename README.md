# smv

## The pipeline
1. Formalize a subset of NuSMV language by defining an AST and a eval function which converts it into a Kripke structure
2. Formalize SMVX, which is an extension of NuSMV to accept lists, with a evalSmvx to convert it into a Kripke structure
3. Define the transpiler which converts SMVX AST into NuSMV AST
4. Prove semantics preservation of the parser ie: `evalSmvx(smvx_code) = eval(transpile(smvx_code))`

## NuSMV formalization
This repo formalizes a subset of NuSMV language, with a grammar that accepts this sample code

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

## SMVX formalization
We'll then define a syntax tree for smvx (NuSMV extension with lists) to parse a program like

```smvx
MODULE main
VAR
  bits : [counter_cell(TRUE)];
  bits.append(counter_cell(bits[0].carry_out));
  bits.append(counter_cell(bits[1].carry_out));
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

