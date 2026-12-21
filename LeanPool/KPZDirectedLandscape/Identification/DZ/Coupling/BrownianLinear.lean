/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Hit.LinearBoundary

/-!
# Linear-boundary bound for Brownian motion at an arbitrary base point

For the two-sided Brownian motion of diffusion coefficient `2` and slope `m`, and any base point
`b`, `P[∃ x, u + c |x - b| < |f x - f b - m (x - b)|] ≤ 4 e^{-c u}`
(`brownian_linear_tail`): the host's linear-boundary crossing bound on both sides of `b`. With
`c u` large this is at once a modulus bound at `b` and a growth bound at infinity; it replaces
the "standard Brownian motion estimates" of Dauvergne–Zhang (arXiv:2412.13032, §3.3).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape.Brownian

/-- **Two-sided linear-boundary bound at the base point `b`.** -/
theorem brownian_linear_tail (m b : ℝ) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)) {f | ∃ x, u + c * |x - b| < |f x - f b - m * (x - b)|} ≤
      ENNReal.ofReal (4 * Real.exp (-(c * u))) := by
  set W := brownianLaw 2 m
  have hW := is_two_sided_brownian_brownianLaw 2 m
  set V := W.map (addDrift (-m))
  have hV : is_two_sided_wiener₂ V := by
    change is_two_sided_brownian 2 0 V
    simpa only [add_neg_cancel] using is_two_sided_brownian_map_addDrift hW (-m)
  let T : C(ℝ, ℝ) → C(ℝ, ℝ) := fun g => g.comp ⟨Neg.neg, continuous_neg⟩
  have hT : (V : Measure C(ℝ, ℝ)).map T = V :=
    (hasLaw_time_reverse hV (by
      simpa only [neg_zero] using (show is_two_sided_brownian 2 0 V from hV))).map_eq
  have hTm : Measurable T :=
    ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (-t)
  have hD := measurable_addDrift (-m)
  let U : ℝ → Set C(ℝ, ℝ) := fun s => {g | ∃ t : ℝ, 0 ≤ t ∧ u + c * t ≤ |g (s + t) - g s|}
  have hU : ∀ s, (V : Measure C(ℝ, ℝ)) (U s) ≤ ENNReal.ofReal (2 * Real.exp (-(c * u))) :=
    fun s => measure_crosses_linear_boundary_le hV s hc hu
  have hsub : {f : C(ℝ, ℝ) | ∃ x, u + c * |x - b| < |f x - f b - m * (x - b)|} ⊆
      addDrift (-m) ⁻¹' U b ∪ (T ∘ addDrift (-m)) ⁻¹' U (-b) := by
    rintro f ⟨x, hx⟩
    rcases le_or_gt b x with h0 | h0
    · left
      refine ⟨x - b, by linarith, ?_⟩
      have e : addDrift (-m) f (b + (x - b)) - addDrift (-m) f b = f x - f b - m * (x - b) := by
        simp only [addDrift, ContinuousMap.coe_mk, add_sub_cancel]; ring
      rw [e]
      rw [abs_of_nonneg (by linarith : 0 ≤ x - b)] at hx
      exact hx.le
    · right
      refine ⟨b - x, by linarith, ?_⟩
      have e : (T (addDrift (-m) f)) (-b + (b - x)) - (T (addDrift (-m) f)) (-b) =
          f x - f b - m * (x - b) := by
        simp only [T, addDrift, ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg]
        rw [show -(-b + (b - x)) = x by ring]
        ring
      change u + c * (b - x) ≤ |(T (addDrift (-m) f)) (-b + (b - x)) - (T (addDrift (-m) f)) (-b)|
      rw [e]
      rw [abs_of_neg (by linarith : x - b < 0)] at hx
      linarith
  have h1 : (W : Measure C(ℝ, ℝ)) (addDrift (-m) ⁻¹' U b) ≤
      ENNReal.ofReal (2 * Real.exp (-(c * u))) := by
    refine (Measure.le_map_apply hD.aemeasurable _).trans ?_
    rw [← ProbabilityMeasure.toMeasure_map]
    exact hU b
  have h2 : (W : Measure C(ℝ, ℝ)) ((T ∘ addDrift (-m)) ⁻¹' U (-b)) ≤
      ENNReal.ofReal (2 * Real.exp (-(c * u))) := by
    refine (Measure.le_map_apply (hTm.comp hD).aemeasurable _).trans ?_
    rw [← Measure.map_map hTm hD, ← ProbabilityMeasure.toMeasure_map, hT]
    exact hU (-b)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = ENNReal.ofReal (4 * Real.exp (-(c * u))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end KPZIdentification.DZ.Coupling

end
