/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakLine
public import LeanPool.C187.C187NodalLineRestriction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the nodal restriction and its derivatives along a product coordinate. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace C187

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

section

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SigmaFinite μ]

/-- Integrating the one-dimensional weak identities against a smooth test on the
product gives the weak derivative in the second coordinate. -/
theorem integral_mul_fderiv_snd_of_acl {f g q : Y × ℝ → ℝ}
    (h : ∀ᵐ y ∂μ, (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ f (y, t)) a b) ∧
      ∀ᵐ t, HasDerivAt (fun s ↦ f (y, s)) (g (y, t)) t)
    (hq : ContDiff ℝ ∞ q) (hcq : HasCompactSupport q)
    (hL : Integrable (fun p ↦ f p * (fderiv ℝ q p) (0, 1)) (μ.prod volume))
    (hR : Integrable (fun p ↦ g p * q p) (μ.prod volume)) :
    (∫ p, f p * (fderiv ℝ q p) (0, 1) ∂(μ.prod volume)) =
      -(∫ p, g p * q p ∂(μ.prod volume)) := by
  rw [integral_prod _ hL, integral_prod _ hR, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ ↦ q (y, t)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hclosed : IsClosedEmbedding (fun t : ℝ ↦ (y, t)) := by
    refine ⟨isEmbedding_prodMkRight y, ?_⟩
    rw [show range (fun t : ℝ ↦ (y, t)) = {y} ×ˢ (univ : Set ℝ) from by
      ext ⟨x, t⟩
      simp [eq_comm]]
    exact isClosed_singleton.prod isClosed_univ
  have hsupp : HasCompactSupport (fun t : ℝ ↦ q (y, t)) :=
    IsCompact.of_isClosed_subset (hclosed.isCompact_preimage hcq) isClosed_closure
      (tsupport_comp_subset_preimage q hclosed.continuous)
  have hderiv (t : ℝ) : deriv (fun s : ℝ ↦ q (y, s)) t =
      (fderiv ℝ q (y, t)) (0, 1) := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    exact (((hq.differentiable (by simp)) (y, t)).hasFDerivAt.comp_hasDerivAt t
      hpair).deriv
  simpa only [hderiv] using integral_mul_deriv_of_acl hy.1 hy.2 hsmooth hsupp

end

/-- True nodal-domain selection on configuration space preserves the a.e. ACL
data in any product chart whose coordinate lines are continuous. -/
theorem ae_acl_nodalRestriction {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {ψ : X → ℝ} {g : X → ℝ} (hψ : Continuous ψ) (S : Set (NodalDomains ψ))
    (γ : Y × ℝ → X) (hγ : ∀ y, Continuous (fun t : ℝ ↦ γ (y, t)))
    (h : ∀ᵐ y ∂μ, (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ ψ (γ (y, t))) a b) ∧
      ∀ᵐ t, HasDerivAt (fun s ↦ ψ (γ (y, s))) (g (γ (y, t))) t) :
    ∀ᵐ y ∂μ,
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (nodalUnion ψ S).indicator ψ (γ (y,
          t))) a b) ∧
      ∀ᵐ t, HasDerivAt (fun s ↦ (nodalUnion ψ S).indicator ψ (γ (y, s)))
        ((nodalUnion ψ S).indicator g (γ (y, t))) t := by
  filter_upwards [h] with y hy
  constructor
  · intro a b
    exact absolutelyContinuousOnInterval_nodalLineRestriction hψ (hγ y) S (hy.1 a b)
  · exact ae_hasDerivAt_nodalLineRestriction_univ hψ (hγ y) S hy.1 hy.2

end C187

end
