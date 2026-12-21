/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Hit.Eventual
import LeanPool.KPZDirectedLandscape.Brownian.Reflect.Terminal

/-! A two-sided linear-boundary estimate from the eventual lower hitting law. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

private def eventualLowerHit (s u : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -u}

private theorem measurable_hitNeg : Measurable (fun f : C(ℝ, ℝ) => -f) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg

private theorem measurableSet_eventualLowerHit (s u : ℝ) :
    MeasurableSet (eventualLowerHit s u) := by
  have he : eventualLowerHit s u =
      ⋃ n : ℕ, (fun f : C(ℝ, ℝ) => -f) ⁻¹' upperHit s (n : ℝ≥0) u := by
    ext f
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      refine ⟨n, t, ⟨ht, ?_⟩, ?_⟩
      · exact_mod_cast hn
      · simp only [ContinuousMap.neg_apply]
        linarith
    · rintro ⟨_, t, ht, h⟩
      refine ⟨t, ht.1, ?_⟩
      simp only [ContinuousMap.neg_apply] at h
      linarith
  rw [he]
  exact MeasurableSet.iUnion fun n => (measurableSet_upperHit s n u).preimage measurable_hitNeg

private theorem preimage_eventualLowerHit_addDrift (s c u : ℝ) :
    addDrift c ⁻¹' eventualLowerHit s u =
      {f : C(ℝ, ℝ) | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -(u + c * t)} := by
  ext f
  change (∃ t : ℝ, 0 ≤ t ∧ (f (s + t) + c * (s + t)) - (f s + c * s) ≤ -u) ↔
    (∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -(u + c * t))
  simp only [mul_add]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => by linarith, fun h => by linarith⟩

private theorem measure_lower_linear_side {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) {f | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -(u + c * t)} =
      ENNReal.ofReal (Real.exp (-(c * u))) := by
  have hW₀ : is_two_sided_brownian 2 0 W := hW
  have hWc : is_two_sided_brownian 2 c (W.map (addDrift c)) := by
    simpa only [zero_add] using is_two_sided_brownian_map_addDrift hW₀ c
  rw [← preimage_eventualLowerHit_addDrift, ← ProbabilityMeasure.map_apply' W (measurable_addDrift
    c).aemeasurable
    (measurableSet_eventualLowerHit s u)]
  exact measure_hits_lower_eq hWc hc s hu

theorem measure_crosses_linear_boundary_le {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) {f | ∃ t : ℝ, 0 ≤ t ∧ u + c * t ≤ |f (s + t) - f s|} ≤
      ENNReal.ofReal (2 * Real.exp (-(c * u))) := by
  let L : Set C(ℝ, ℝ) := {f | ∃ t : ℝ, 0 ≤ t ∧ f (s + t) - f s ≤ -(u + c * t)}
  let N : C(ℝ, ℝ) → C(ℝ, ℝ) := fun f => -f
  have hsplit :
      {f : C(ℝ, ℝ) | ∃ t : ℝ, 0 ≤ t ∧ u + c * t ≤ |f (s + t) - f s|} =
        L ∪ N ⁻¹' L := by
    ext f
    constructor
    · rintro ⟨t, ht, h⟩
      rcases le_or_gt 0 (f (s + t) - f s) with hx | hx
      · right
        refine ⟨t, ht, ?_⟩
        rw [abs_of_nonneg hx] at h
        change (-f) (s + t) - (-f) s ≤ _
        simp only [ContinuousMap.neg_apply]
        linarith
      · left
        refine ⟨t, ht, ?_⟩
        rw [abs_of_neg hx] at h
        linarith
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, ht, (show u + c * t ≤ -(f (s + t) - f s) by linarith).trans (neg_le_abs _)⟩
      · change (-f) (s + t) - (-f) s ≤ -(u + c * t) at h
        simp only [ContinuousMap.neg_apply] at h
        exact ⟨t, ht, (show u + c * t ≤ f (s + t) - f s by linarith).trans (le_abs_self _)⟩
  have hL : MeasurableSet L := by
    change MeasurableSet {f : C(ℝ, ℝ) | ∃ t : ℝ, 0 ≤ t ∧
      f (s + t) - f s ≤ -(u + c * t)}
    rw [← preimage_eventualLowerHit_addDrift]
    exact (measurableSet_eventualLowerHit s u).preimage (measurable_addDrift c)
  have hW₀ : is_two_sided_brownian 2 0 W := hW
  have hn := hasLaw_neg hW₀ (V := W) (by simpa only [neg_zero] using hW₀)
  have hneg : (W : Measure C(ℝ, ℝ)) (N ⁻¹' L) = (W : Measure C(ℝ, ℝ)) L := by
    rw [← Measure.map_apply (show Measurable N from measurable_hitNeg) hL, hn.map_eq]
  rw [hsplit]
  calc
    _ ≤ (W : Measure C(ℝ, ℝ)) L + (W : Measure C(ℝ, ℝ)) (N ⁻¹' L) := measure_union_le _ _
    _ = _ := by
      rw [hneg, show (W : Measure C(ℝ, ℝ)) L =
        ENNReal.ofReal (Real.exp (-(c * u))) from measure_lower_linear_side hW s hc hu,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

end KPZDirectedLandscape.Brownian
