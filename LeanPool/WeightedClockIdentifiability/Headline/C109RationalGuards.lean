/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109PhysicalUniqueness
public import LeanPool.WeightedClockIdentifiability.Headline.C109BranchGuards
public import LeanPool.WeightedClockIdentifiability.Connected43GuardExpressions

/-! Exact cofactor expressions for the all-length branch guards.
Their validity is proved from the physical normalized observation chart. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109BranchGuards
open CXS61.SharedRankOneCycles CXS61.PhysicalResponse CXS61.PositiveResponse
open CXS6106n.RationalCertificateClearing CXS6106n.PhysicalTransferExpressions
open CXS6106n.Connected43GuardExpressions (expressionB_valid_of_killed_det)
open CXS6106n.MatrixObservations CXS6106n.ObservationSeparation CXS6106n.SparseDeterminants

namespace C109RationalGuards

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] {src dst : E → Fin (N + 1)}

/-- The rank-one identity gives the normalization divisor as an entry of
the physical difference A − B, with no additional current variables. -/
def entry (p : Layout (n := n) src dst) (i k : Control n) :
    RationalExpression (E × Bool) :=
  let u := p.edge i
  let v := p.edge k
  let b₀ := expressionB src dst u v
  b₀.div ((expressionA src dst u v).sub b₀)

private theorem diff_eq (x : Model n N E) (i k : Control n) :
    A x i k - B x i k = j x i * h x k := by
  rw [physical_pair x]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, add_sub_cancel_left]

/-- The entry expression gives the actual generator-level normalized matrix. -/
theorem entry_eval (x : Model n N E) (i k : Control n) :
    (entry x.layout i k).evaluate (rateAssignment x.f x.r) = Z x i k := by
  change (expressionB x.src x.dst (x.layout.edge i) (x.layout.edge k)).evaluate
      (rateAssignment x.f x.r) *
    ((expressionA x.src x.dst (x.layout.edge i) (x.layout.edge k)).evaluate
      (rateAssignment x.f x.r) -
    (expressionB x.src x.dst (x.layout.edge i) (x.layout.edge k)).evaluate
      (rateAssignment x.f x.r))⁻¹ = _
  rw [expressionA_evaluate, expressionB_evaluate]
  change B x i k * (A x i k - B x i k)⁻¹ = B x i k / (j x i * h x k)
  rw [diff_eq x i k, div_eq_mul_inv]

theorem entry_valid (x : Model n N E) (hg : ∀ i, signal (j x) (h x) i ≠ 0) (i k : Control n) :
    (entry x.layout i k).ValidAt (rateAssignment x.f x.r) := by
  classical
  have hp := CXS6106n.ConnectedEdgeResponse.physical_prerequisites _ _ _ _ x.hf x.hr x.connected
  have hb := expressionB_valid_of_killed_det x.src x.dst x.f x.r
    hp.2.1 (x.layout.edge i) (x.layout.edge k)
  constructor
  · exact hb
  constructor
  · constructor
    · change True ∧ True ∧ CXS6106n.PhysicalTransferPolynomials.evaluation x.f x.r
        (CXS6106n.PhysicalTransferPolynomials.denominatorA x.src x.dst) ≠ 0
      exact ⟨trivial, trivial,
        by rw [CXS6106n.PhysicalTransferPolynomials.eval_denominatorA]; exact hp.1⟩
    · exact hb
  · change (expressionA x.src x.dst (x.layout.edge i) (x.layout.edge k)).evaluate
        (rateAssignment x.f x.r) +
      -(expressionB x.src x.dst (x.layout.edge i) (x.layout.edge k)).evaluate
        (rateAssignment x.f x.r) ≠ 0
    rw [expressionA_evaluate, expressionB_evaluate, ← sub_eq_add_neg]
    change A x i k - B x i k ≠ 0
    rw [diff_eq x i k]
    obtain ⟨hj, hh⟩ := signal_factors_nonzero _ _ hg
    exact mul_ne_zero (hj i) (hh k)

/-- Reorder the symbolic entries before constructing each branch residual. -/
def branchEntry (p : Layout (n := n) src dst) (q : Branch (Path n)) (i k : Control n) :
    RationalExpression (E × Bool) :=
  if q.flip i k then entry p k i else entry p i k

/-- The rational expression obtained by eliminating the anchor-row unknown. -/
def branchResidual (p : Layout (n := n) src dst) (q : Branch (Path n)) (i : Control n) :
    RationalExpression (E × Bool) :=
  let Y := branchEntry p q
  let C := fun e ↦ (Y e b).sub (Y e c)
  let R := fun e ↦ (Y e a).sub (Y e c)
  ((C a).mul (R i)).sub ((C i).mul (R a))

/-- The sum of squared residuals for the two remaining anchor rows. -/
def anchorExpression (p : Layout (n := n) src dst) (q : Branch (Path n)) :
    RationalExpression (E × Bool) :=
  let g := branchResidual p q b
  let h := branchResidual p q c
  (g.mul g).add (h.mul h)

private theorem branchEntry_eval (x : Model n N E) (q : Branch (Path n)) (i k : Control n) :
    (branchEntry x.layout q i k).evaluate (rateAssignment x.f x.r) = oriented (Z x) q i k := by
  change (if q.flip i k then entry x.layout k i else entry x.layout i k).evaluate _ =
    (if q.flip i k then Z x k i else Z x i k)
  split_ifs <;> apply entry_eval

theorem branchResidual_eval (x : Model n N E) (q : Branch (Path n)) (i : Control n) :
    (branchResidual x.layout q i).evaluate (rateAssignment x.f x.r) =
      C109BranchGuards.residual (oriented (Z x) q) i := by
  simp only [branchResidual, RationalExpression.sub, RationalExpression.evaluate, branchEntry_eval,
    C109BranchGuards.residual, coef, C109BranchGuards.rhs, sub_eq_add_neg]

theorem anchorExpression_eval (x : Model n N E) (q : Branch (Path n)) :
    (anchorExpression x.layout q).evaluate (rateAssignment x.f x.r) =
      anchorResidual (oriented (Z x) q) := by
  simp only [anchorExpression, RationalExpression.evaluate, branchResidual_eval, anchorResidual,
    pow_two]

end

end C109RationalGuards

end
