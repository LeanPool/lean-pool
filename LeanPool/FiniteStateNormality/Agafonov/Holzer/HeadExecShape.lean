/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgram

/-!
# Inversion of read and motion executions

Holzer, TCS 286 (2002), Theorem 6, reverse half.  Case analysis on `HeadExec`
for the programs `act` and `read` cannot be done directly with `cases`, because
the return type indices `Unit` and `InputSymbol` are not constructor patterns.
The shape predicate below is computed by recursion on the program with a
variable return type, so that one general inversion lemma serves both.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- What a successful execution of a program must satisfy, for the programs
`act` and `read`; trivial for every other program. -/
def headExecShape {k : ℕ} (w : List Bool) :
    {ρ : Type} → HeadProg k ρ → HeadPos k w.length → ρ →
      HeadPos k w.length → Prop
  | _, .act m, p, _, q => HeadMotionRel w m p q
  | _, .read i, p, a, q => a = headMarkInput (HolzerRead w (p i)) ∧ q = p
  | _, _, _, _, _ => True

/-- Every successful execution satisfies its shape. -/
theorem headExec_shape {k : ℕ} {w : List Bool} {ρ : Type}
    {P : HeadProg k ρ} {p q : HeadPos k w.length} {r : ρ}
    (h : HeadExec w P p r q) : headExecShape w P p r q := by
  cases h with
  | act hm => exact hm
  | read i p => exact ⟨rfl, rfl⟩
  | ret _ _ => trivial
  | pick _ _ => trivial
  | bind _ _ => trivial
  | loopDone _ => trivial
  | loopAgain _ _ => trivial

/-- Inversion of a motion instruction. -/
theorem headExec_act_inv {k : ℕ} {w : List Bool} {m : Fin k → HolzerDir}
    {p q : HeadPos k w.length}
    (h : HeadExec w (.act m) p () q) : HeadMotionRel w m p q :=
  headExec_shape h

/-- Inversion of a read instruction. -/
theorem headExec_read_inv {k : ℕ} {w : List Bool} {i : Fin k}
    {p q : HeadPos k w.length} {a : InputSymbol}
    (h : HeadExec w (.read i) p a q) :
    a = headMarkInput (HolzerRead w (p i)) ∧ q = p :=
  headExec_shape h

end Agafonov.Holzer
