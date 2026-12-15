/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PositiveRightMass

/-! The physical left zero-mode projector has exactly the sum of its one-column state masses.
This is the unpaired-left term of DRE45's G5 identity. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45ZeroLeftTrace
open C003B.BlockGap C149.DRE45ThreeSectorG5

variable {k I : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I]

omit [DecidableEq k] [DecidableEq I] in
/-- The same physical zero-left projector has precisely its zero-mode trace;
there is no rank choice, phase choice, or assumption on off-diagonal tau. -/
theorem zero_left_trace_sum
    (tau : Matrix k k ℂ) (E : Matrix k I ℂ) (sigma : I → ℝ) :
    rTr (tau * Pzero E sigma) =
      ∑ i : I, if sigma i = 0 then
        (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau *
            C149.DRE45ThreeSectorG5.col E i) () ()).re else 0 := by
  classical
  have hcol (i : I) :
      rTr (tau * (C149.DRE45ThreeSectorG5.col E i * (C149.DRE45ThreeSectorG5.col E i)ᴴ)) =
        (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau * C149.DRE45ThreeSectorG5.col E i) ()
          ()).re := by
    calc
      rTr (tau * (C149.DRE45ThreeSectorG5.col E i * (C149.DRE45ThreeSectorG5.col E i)ᴴ)) =
          rTr ((tau * C149.DRE45ThreeSectorG5.col E i) * (C149.DRE45ThreeSectorG5.col E
            i)ᴴ) := by rw [Matrix.mul_assoc]
      _ = rTr ((C149.DRE45ThreeSectorG5.col E i)ᴴ * (tau * C149.DRE45ThreeSectorG5.col E
        i)) := rTr_mul_comm _ _
      _ = rTr ((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau * C149.DRE45ThreeSectorG5.col E
        i) := by rw [Matrix.mul_assoc]
      _ = (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau * C149.DRE45ThreeSectorG5.col E i) ()
        ()).re := by
        simp [rTr, Matrix.trace]
  let P (i : I) : Matrix k k ℂ :=
    if sigma i = 0 then C149.DRE45ThreeSectorG5.col E i * (C149.DRE45ThreeSectorG5.col E i)ᴴ else 0
  change rTr (tau * ∑ i, P i) =
    ∑ i : I, if sigma i = 0 then
      (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau * C149.DRE45ThreeSectorG5.col E i) () ()).re else 0
  have hsum (s : Finset I) :
      rTr (tau * ∑ i ∈ s, P i) =
        ∑ i ∈ s, if sigma i = 0 then
          (((C149.DRE45ThreeSectorG5.col E i)ᴴ * tau *
            C149.DRE45ThreeSectorG5.col E i) () ()).re else 0 := by
    induction s using Finset.induction_on with
    | empty => simp [rTr]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, Matrix.mul_add, rTr_add, ih]
        by_cases hz : sigma a = 0
        · simp [P, hz, hcol a]
        · simp [P, hz, rTr]
  exact hsum Finset.univ

end C149.DRE45ZeroLeftTrace
