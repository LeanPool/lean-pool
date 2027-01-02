/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Match

/-!
# Residual tensors

The finite-rank bilinear residual used between numerical bounds and
spectator cancellation. Also, the audit-induced numerical condition.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation

variable {β : ℝ}

/-- A finite collection of bilinear functions on letter probes,
with a global weight. -/
structure Residual (σ : Type) where
  /-- The finite index type of the bilinear terms. -/
  ι : Type
  [finite : Fintype ι]
  /-- The real bilinear function on letter probes for each index. -/
  tensor : ι → QCol σ →ₗ[ℝ] QCol σ →ₗ[ℝ] ℝ
  /-- The global real weight of the residual. -/
  coeff : ℝ

attribute [instance] Residual.finite

namespace Residual

variable {σ I : Type} [Finite σ] [Fintype I] (r : Residual σ)

/-- Residual payment: square *after* summing over letters. -/
def cost (x y : QCol (I × σ)) : ℝ :=
  r.coeff * ∑ a, (∑ i : I, r.tensor a (QMat.slot σ i * x) (QMat.slot σ i * y)) ^ 2

/-- The form `f` bounds the word Euler form minus the residual cost from above on all probes. -/
def Covers (e : QEuler σ) (f : QEuler (I × σ)) : Prop :=
  ∀ x y : QCol (I × σ), e.word I x.cov y.cov - r.cost x y ≤ f x.cov y.cov

end Residual

/-- Control of pair data: the Hessian difference is bounded by the error and bounded along separated
directions. -/
structure PairData.Control (P : PairData β) : Prop where
  small {I : Type} [Finite I] [Nonempty I] (x y : QCol (I × Bool)) :
    P.diff I x.cov y.cov ≤ P.err * ‖x‖^2 * ‖y‖^2
  stable {I : Type} [Finite I] [Nonempty I] (i : I)
      (x y z : QCol (I × Bool)) :
    QMat.slot Bool i * y = 0 →
    (∀ j, j ≠ i → QMat.slot Bool j * z = 0) →
    ∃ C : ℝ, ∀ t : ℝ, P.diff I (x + t • z).cov y.cov ≤ C

end OAI.NumberTheory.BSD.RADCOM.Variation
