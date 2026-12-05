/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalTransferPolynomials
public import LeanPool.WeightedClockIdentifiability.RationalCertificateClearing
public import LeanPool.WeightedClockIdentifiability.K4FullInverse

/-! Actual physical cofactor entries as explicit safe rational expressions.
The exact normalized prime K4 supplies a genuine rate-coordinate witness;
chart factor clearing and arbitrary-graph embedding remain separate. -/

@[expose] public section

namespace CXS6106n.PhysicalTransferExpressions

open PhysicalTransferPolynomials RationalCertificateClearing
open CXS61.PhysicalResponse
noncomputable section

variable {E : Type*} [Fintype E] {n : ℕ}

/-- The values assigned to the rate variables of the polynomial ring. -/
def rateAssignment (f r : E → ℝ) : E × Bool → ℝ :=
  fun p => if p.2 then r p.1 else f p.1

/-- The rational expression over rate polynomials for an entry of the `A` matrix. -/
def expressionA (src dst : E → Fin (n + 1)) :
    Matrix E E (RationalExpression (E × Bool)) := fun e g =>
  RationalExpression.div (.polynomial (numeratorA src dst e g))
    (.polynomial (denominatorA src dst))

/-- The rational expression over rate polynomials for an entry of the `B` matrix. -/
def expressionB (src dst : E → Fin (n + 1)) :
    Matrix E E (RationalExpression (E × Bool)) := fun e g =>
  RationalExpression.div (.polynomial (numeratorB src dst e g))
    (.polynomial (denominatorB src dst))

theorem expressionA_evaluate (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e g : E) :
    (expressionA src dst e g).evaluate (rateAssignment f r) =
      CellObservationUniqueness.physicalA src dst f r e g := by
  rw [physicalA_cofactor]
  rfl

theorem expressionB_evaluate (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (e g : E) :
    (expressionB src dst e g).evaluate (rateAssignment f r) =
      CellObservationUniqueness.physicalB src dst f r e g := by
  rw [physicalB_cofactor]
  rfl

variable [DecidableEq E]

omit [DecidableEq E] in
/-- Physical positivity, rather than a supplied safety premise, makes every
full-network cofactor expression valid. -/
theorem positive_expression_validity (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    (∀ e g, (expressionA src dst e g).ValidAt (rateAssignment f r)) ∧
      (∀ e g, (expressionB src dst e g).ValidAt (rateAssignment f r)) := by
  classical
  have h := positive_physical_transfer_polynomials src dst f r hf hr hsupport
  exact ⟨fun _ _ => ⟨trivial, trivial, h.1⟩,
    fun _ _ => ⟨trivial, trivial, h.2.1⟩⟩

/-- The polynomial-variable assignment from the explicit K4 seed rates. -/
def k4SeedAssignment : K4BranchCompleteness.Edge × Bool → ℝ :=
  rateAssignment K4FullInverse.normalizedForward K4FullInverse.normalizedReverse

/-- Evaluation at the actual positive normalized prime rates gives the exact
previously verified physical matrices, without a transfer-equality premise. -/
theorem k4_seed_evaluation :
    (∀ e g, (expressionA K4ObservationBridge.src K4ObservationBridge.dst e g).evaluate
      k4SeedAssignment = K4SeedUniqueness.seedA e g) ∧
    (∀ e g, (expressionB K4ObservationBridge.src K4ObservationBridge.dst e g).evaluate
      k4SeedAssignment = K4SeedUniqueness.seedB e g) := by
  constructor
  · intro e g
    simp only [k4SeedAssignment, expressionA_evaluate,
      K4FullInverse.normalized_seed_transfers.1]
  · intro e g
    simp only [k4SeedAssignment, expressionB_evaluate,
      K4FullInverse.normalized_seed_transfers.2]

theorem k4_seed_validity :
    (∀ e g, (expressionA K4ObservationBridge.src K4ObservationBridge.dst e g).ValidAt
      k4SeedAssignment) ∧
    (∀ e g, (expressionB K4ObservationBridge.src K4ObservationBridge.dst e g).ValidAt
      k4SeedAssignment) :=
  positive_expression_validity _ _ _ _ K4FullInverse.normalized_rates_positive.1
    K4FullInverse.normalized_rates_positive.2 K4ObservationBridge.k4_sensor_support


end
end CXS6106n.PhysicalTransferExpressions
