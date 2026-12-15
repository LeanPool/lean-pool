/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173PosteriorRootDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Posterior root-score differentiation entirely within the physical segment -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call47
open RootDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact normalized posterior real score differentiates the observed
square root on a physical parameter segment using a bound on the full
derivative there. Integrability outside the segment is unnecessary.
Outside values are only dummy representatives used inside the proof. -/
theorem hasDerivWithinAt_posterior_root_on_physical_segment
    {s : Set ℝ} (hs : Convex ℝ s) {a : ℝ} (ha : a ∈ s)
    {R D : ℝ → Ω → ℝ} {S A : Ω → ℝ}
    (hR : ∀ t ∈ s, Integrable (R t) μ) (hA : Integrable A μ)
    (hra : Measurable (R a)) (hn : ∀ x, 0 ≤ R a x) (hpos : 0 < ∫ x, R a x ∂μ)
    (hScore : ∀ᵐ x ∂μ, D a x = R a x * S x)
    (hDer : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivWithinAt (fun z ↦ R z x) (D t x) s t ∧ ‖D t x‖ ≤ A x) :
    HasDerivWithinAt (fun t ↦ √(∫ x, R t x ∂μ))
      ((√(∫ x, R a x ∂μ)/2)*∫ x, S x ∂posterior μ (fun x ↦ ENNReal.ofReal (R a x))) s a := by
  classical
  let F (t : ℝ) : Ω → ℝ := if t ∈ s then R t else 0
  have hF (t : ℝ) : Integrable (F t) μ := by
    by_cases ht : t ∈ s
    · simpa only [F, ite_eq_left ht] using hR t ht
    · simp only [F, ite_eq_right ht, integrable_zero]
  have hFa : F a = R a := by simp only [F, ite_eq_left ha]
  have hDiff : ∀ᵐ x ∂μ, HasDerivWithinAt (fun t ↦ F t x) (F a x*S x) s a := by
    filter_upwards [hScore, hDer] with x hx hsx
    rw [hFa, ← hx]
    exact ((hsx a ha).1).congr (fun t ht ↦ by simp only [F, ite_eq_left ht])
      (by simp only [F, ite_eq_left ha])
  have hBound : ∀ᶠ t in 𝓝[s \ {a}] a, ∀ᵐ x ∂μ,
        ‖slope (fun z ↦ F z x) a t‖ ≤ A x := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ s \ {a})
    filter_upwards [hDer] with x hx
    have ht' : t ≠ a := fun e ↦ ht.2 (Set.mem_singleton_iff.mpr e)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hx z hz).1) (fun z hz ↦ (hx z hz).2) hs ha ht.1
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht'))]
    simpa only [F, ite_eq_left ha, ite_eq_left ht.1] using hh
  have h := hasDerivWithinAt_posterior_root_of_dominated_scores hF hA
    (show Measurable (F a) from hFa ▸ hra)
    (show ∀ x, 0 ≤ F a x from hFa ▸ hn)
    (show 0 < ∫ x, F a x ∂μ from hFa ▸ hpos) hDiff hBound
  rw [hFa] at h
  exact h.congr (fun t ht ↦ by simp only [F, ite_eq_left ht]) (by simp only [F, ite_eq_left ha])

/-- Differentiate a physical integral in a convex scalar segment, with
an integrable majorant on the parameter derivatives only on that
segment. No extension of the physical function is assumed. -/
theorem hasDerivWithinAt_integral_on_segment_of_derivative_bound
    {s : Set ℝ} (hs : Convex ℝ s) {a : ℝ} (ha : a ∈ s)
    {F D : ℝ → Ω → ℝ} {A : Ω → ℝ}
    (hF : ∀ t ∈ s, Integrable (F t) μ) (hA : Integrable A μ)
    (hDer : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivWithinAt (fun z ↦ F z x) (D t x) s t ∧ ‖D t x‖ ≤ A x) :
    HasDerivWithinAt (fun t ↦ ∫ x, F t x ∂μ) (∫ x, D a x ∂μ) s a := by
  let Q (t : ℝ) (x : Ω) := slope (fun z ↦ F z x) a t
  have hNear : ∀ᶠ t in 𝓝[s \ {a}] a, t ∈ s \ {a} := self_mem_nhdsWithin
  have hm : ∀ᶠ t in 𝓝[s \ {a}] a, AEStronglyMeasurable (Q t) μ :=
    hNear.mono fun t ht ↦
      (((hF t ht.1).sub (hF a ha)).aestronglyMeasurable).const_smul (t-a)⁻¹
  have hEq : slope (fun z ↦ ∫ x, F z x ∂μ) a =ᶠ[𝓝[s \ {a}] a]
      (fun t ↦ ∫ x, Q t x ∂μ) := by
    filter_upwards [hNear] with t ht
    change (t-a)⁻¹ • ((∫ x, F t x ∂μ) - (∫ x, F a x ∂μ)) =
      ∫ x, (t-a)⁻¹ • (F t x-F a x) ∂μ
    rw [← integral_sub (hF t ht.1) (hF a ha), ← integral_smul]
  have hb : ∀ᶠ t in 𝓝[s \ {a}] a, ∀ᵐ x ∂μ, ‖Q t x‖ ≤ A x := by
    filter_upwards [hNear] with t ht
    filter_upwards [hDer] with x hx
    have ht' : t ≠ a := fun e ↦ ht.2 (Set.mem_singleton_iff.mpr e)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hx z hz).1) (fun z hz ↦ (hx z hz).2) hs ha ht.1
    change ‖slope (fun z ↦ F z x) a t‖ ≤ A x
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht'))]
    exact hh
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun t ↦ Q t x) (𝓝[s \ {a}] a) (𝓝 (D a x)) :=
    hDer.mono (fun _ hx ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hx a ha).1)
  exact hasDerivWithinAt_iff_tendsto_slope.mpr
    ((tendsto_integral_filter_of_dominated_convergence A hm hb hA hLim).congr' hEq.symm)

end C173.Call47
