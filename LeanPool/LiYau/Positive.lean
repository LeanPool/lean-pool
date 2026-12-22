/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.HeatKernel
public import LeanPool.LiYau.HarnackIff

/-!
# Proposition `positive`, Step 3: from the kernel to positive solutions

If `u(t,x) = ∫ p_t(x,z) dμ₀(z)` for a nonzero positive measure `μ₀` (Step 1, the Widder-type
representation [ESC14, Cor. 4.2, Thm 6.2]), with `u` and `∂ₜu` jointly continuous on
`(0,T) × X` (Step 2), then `log u` satisfies the Li–Yau inequality with the kernel's constants:
the kernel Harnack inequality (Corollary `kernel-Harnack`) integrates against `μ₀`, and
Lemma `Harnack-form` applies. Steps 1 and 2 are hypotheses here.
-/

@[expose] public section

open MeasureTheory Set

namespace LiYau

namespace HeatKernelSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [GeodesicSpace X] (H : HeatKernelSpace X)

/-- **Proposition `positive`** (Step 3), for a solution given by its representation. -/
theorem positive_LY {A Λ δ : ℝ} (hδ : 0 < δ) (hLY : H.LY A Λ δ) {T : ℝ} (μ₀ : Measure X)
    (hμ₀ : μ₀ ≠ 0) (hint : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (H.p t x) μ₀) (u' : ℝ → X → ℝ)
    (hu : ContinuousOn (fun q : ℝ × X => ∫ z, H.p q.1 q.2 z ∂μ₀) (Ioo 0 T ×ˢ univ))
    (hu' : ContinuousOn (fun q : ℝ × X => u' q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ∫ z, H.p s x z ∂μ₀) (u' t x) t) :
    ∀ t ∈ Ioo 0 T, H.Floc univ (fun x => Real.log (∫ z, H.p t x z ∂μ₀)) ∧
      ∀ᵐ y ∂H.μ, H.Γ (fun x => Real.log (∫ z, H.p t x z ∂μ₀)) y ≤
        δ * (u' t y / ∫ z, H.p t y z ∂μ₀) + Λ + A / t := by
  have hpos : ∀ t ∈ Ioo 0 T, ∀ x, 0 < ∫ z, H.p t x z ∂μ₀ := by
    intro t ht x
    rw [integral_pos_iff_support_of_nonneg (fun z => (H.pos t ht.1 x z).le) (hint t ht x)]
    have e : Function.support (H.p t x) = univ :=
      eq_univ_of_forall fun z => (H.pos t ht.1 x z).ne'
    rw [e]; exact Measure.measure_univ_pos.2 hμ₀
  have hf : ContinuousOn (fun q : ℝ × X => Real.log (∫ z, H.p q.1 q.2 z ∂μ₀))
      (Ioo 0 T ×ˢ univ) := hu.log fun q hq => (hpos q.1 hq.1 q.2).ne'
  have hf' : ContinuousOn (fun q : ℝ × X => u' q.1 q.2 / ∫ z, H.p q.1 q.2 z ∂μ₀)
      (Ioo 0 T ×ˢ univ) := hu'.div hu fun q hq => (hpos q.1 hq.1 q.2).ne'
  have hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => Real.log (∫ z, H.p s x z ∂μ₀))
      (u' t x / ∫ z, H.p t x z ∂μ₀) t := fun t ht x =>
    (hderiv t ht x).log (hpos t ht x).ne'
  refine (LY_iff_harnack H.toEnergyStructure (a := 0) (b := T) hδ le_rfl
    (fun t x => Real.log (∫ z, H.p t x z ∂μ₀)) (fun t x => u' t x / ∫ z, H.p t x z ∂μ₀)
    hf hf' hd).2 ?_
  intro s hs t ht hst x y
  have hK := fun z => H.kernel_harnack_of_LY hδ hLY hs.1 hst x y z
  have hts : 0 < t / s := div_pos ht.1 hs.1
  have hle : ∫ z, H.p s x z ∂μ₀ ≤ (∫ z, H.p t y z ∂μ₀) * (t / s) ^ (A / δ) *
      Real.exp (Λ * (t - s) / δ + δ * dist x y ^ 2 / (4 * (t - s))) := by
    rw [← integral_mul_const, ← integral_mul_const]
    exact integral_mono (hint s hs x) (((hint t ht y).mul_const _).mul_const _) hK
  have hu1 := hpos s hs x
  have hu2 := hpos t ht y
  have hlog := Real.log_le_log hu1 hle
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hu2.ne' (by positivity),
    Real.log_rpow hts, Real.log_exp] at hlog
  simp only [harnackGap]
  linarith

end HeatKernelSpace

end LiYau
