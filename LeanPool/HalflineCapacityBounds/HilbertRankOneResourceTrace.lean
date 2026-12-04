/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertResourceFormTransport

/-! Exact resource trace of the actual rank-one Hilbert operator. The extended
trace may be infinite; the cutoff-norm representation is a conclusion. -/

@[expose] public section

noncomputable section
open InnerProductSpace Filter
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

omit [CompleteSpace H] in
theorem particleDiagonal_rankOne (b : HilbertBasis ι ℂ H) (f : H) (k : ι) :
    particleDiagonal b (rankOne ℂ f f) k = ‖inner ℂ (b k) f‖ ^ 2 := by
  simp only [particleDiagonal, inner_right_rankOne_apply]
  rw [← inner_conj_symm f (b k), mul_comm, RCLike.conj_mul]
  norm_cast

omit [CompleteSpace H] in
theorem positiveParticleTrace_rankOne (b : HilbertBasis ι ℂ H) (f : H) :
    positiveParticleTrace b (rankOne ℂ f f) = ENNReal.ofReal (‖f‖ ^ 2) := by
  unfold positiveParticleTrace
  simp_rw [particleDiagonal_rankOne]
  exact tsum_ofReal_norm_sq_inner b f

theorem resourceSandwich_rankOne (S : H →L[ℂ] H) (f : H) :
    resourceSandwich S (rankOne ℂ f f) = rankOne ℂ (S f) (S f) := by
  ext x
  simp [resourceSandwich, mul_apply_eq_comp, rankOne_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem boundedResourceTrace_rankOne (b : HilbertBasis ι ℂ H)
    (S : H →L[ℂ] H) (f : H) :
    boundedResourceTrace b S (rankOne ℂ f f) = ENNReal.ofReal (‖S f‖ ^ 2) := by
  rw [boundedResourceTrace, resourceSandwich_rankOne, positiveParticleTrace_rankOne]

/-- Full resource trace is exactly the supremum of the cutoff-vector squared
norms. No finite-trace, normalization, form-domain, or representation hypothesis. -/
theorem positiveResourceTrace_rankOne (b : HilbertBasis ι ℂ H)
    (R : ResourceCutoffs (H := H)) (f : H) :
    positiveResourceTrace b R (rankOne ℂ f f) = ⨆ n, ENNReal.ofReal (‖R.cutoff n f‖ ^ 2) := by
  unfold positiveResourceTrace
  simp_rw [boundedResourceTrace_rankOne]

theorem positiveResourceTrace_rankOne_basis_independent
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (R : ResourceCutoffs (H := H)) (f : H) :
    positiveResourceTrace b R (rankOne ℂ f f) = positiveResourceTrace c R (rankOne ℂ f f) := by
  rw [positiveResourceTrace_rankOne, positiveResourceTrace_rankOne]

/-- Convergence of the actual cutoff vector derives its whole density trace.
This is the useful interface for a physical multiplier construction. -/
theorem positiveResourceTrace_rankOne_of_tendsto (b : HilbertBasis ι ℂ H)
    (R : ResourceCutoffs (H := H)) (f y : H)
    (hy : Tendsto (fun n => R.cutoff n f) atTop (𝓝 y)) :
    positiveResourceTrace b R (rankOne ℂ f f) = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [positiveResourceTrace_rankOne]
  apply iSup_eq_of_tendsto
  · intro m n hmn
    exact ENNReal.ofReal_le_ofReal (R.monotone_norm f hmn)
  · exact (ENNReal.continuous_ofReal.tendsto _).comp (hy.norm.pow 2)

theorem positiveResourceTrace_rankOne_form (b : HilbertBasis ι ℂ H)
    {D : Submodule ℂ H} {E : PositiveForm D}
    (R : FormCutoffRepresentation D E) (f : D) :
    positiveResourceTrace b R.cutoffs (rankOne ℂ (f : H) (f : H)) =
      ENNReal.ofReal (E.form f f).re := by
  rw [positiveResourceTrace_rankOne_of_tendsto b R.cutoffs (f : H) (R.root f) (R.converges f)]
  rw [R.pairing]
  change ENNReal.ofReal (‖R.root f‖ ^ 2) =
    ENNReal.ofReal (RCLike.re (inner ℂ (R.root f) (R.root f)))
  rw [inner_self_eq_norm_sq]

end C112.Hilbert
