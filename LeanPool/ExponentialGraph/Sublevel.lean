/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Diameter bound for a one-dimensional sublevel set -/

public section
namespace ExponentialGraph
open Set MeasureTheory

private theorem sublevel_distance {g g' : ℝ → ℝ} {a b c η : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hc : ∀ x ∈ Icc a b, c ≤ g' x) (hc₀ : 0 < c)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hgs : |g s| ≤ η) (hgt : |g t| ≤ η) (hst : s < t) : t - s ≤ 2 * η / c := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hcont : ContinuousOn g (Icc s t) := fun x hx ↦ (hd x
    (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzg⟩ := exists_hasDerivAt_eq_slope g g' hst hcont
    (fun x hx ↦ hd x (hsub (Ioo_subset_Icc_self hx)))
  have hzg₁ := hc z (hsub (Ioo_subset_Icc_self hz))
  rw [hzg, le_div_iff₀ (sub_pos.mpr hst)] at hzg₁
  have hl := (abs_le.mp hgs).1
  have hu := (abs_le.mp hgt).2
  apply (le_div_iff₀ hc₀).2
  rw [mul_comm]
  linarith only [hzg₁, hl, hu]

/-- If a real-valued function has derivative at least `c > 0` on a closed bounded
interval, its sublevel set for `|g| ≤ η` has length at most `2η/c`. -/
theorem volume_real_sublevel_of_deriv_ge {g g' : ℝ → ℝ} {a b c η : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hc : ∀ x ∈ Icc a b, c ≤ g' x) (hc₀ : 0 < c) (hη : 0 ≤ η) :
    volume {x ∈ Icc a b | |g x| ≤ η} ≤ ENNReal.ofReal (2 * η / c) := by
  let S := {x ∈ Icc a b | |g x| ≤ η}
  have hS : S ⊆ Icc a b := fun _ hx ↦ hx.1
  have hu : BddAbove S := ⟨b, fun _ hx ↦ (hS hx).2⟩
  have hl : BddBelow S := ⟨a, fun _ hx ↦ (hS hx).1⟩
  by_cases hne : S.Nonempty
  · have hdif : ∀ s ∈ S, ∀ t ∈ S, t - s ≤ 2 * η / c := by
      intro s hs t ht
      by_cases hst : s < t
      · exact sublevel_distance hd hc hc₀ (hS hs) (hS ht) hs.2 ht.2 hst
      · have hpos : 0 ≤ 2 * η / c := div_nonneg (mul_nonneg (by norm_num) hη) hc₀.le
        exact (sub_nonpos.mpr (le_of_not_gt hst)).trans hpos
    have hdiam : sSup S - sInf S ≤ 2 * η / c := by
      apply sub_le_iff_le_add.2
      apply csSup_le hne
      intro t ht
      have h : t - 2 * η / c ≤ sInf S := by
        apply le_csInf hne
        intro s hs
        linarith only [hdif s hs t ht]
      linarith only [h]
    calc
      volume S ≤ volume (Icc (sInf S) (sSup S)) :=
        measure_mono (fun _ hx ↦ ⟨csInf_le hl hx, le_csSup hu hx⟩)
      _ ≤ ENNReal.ofReal (2 * η / c) := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal hdiam
  · change volume S ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- The same length bound for a derivative at most `-c`. -/
theorem volume_real_sublevel_of_deriv_le {g g' : ℝ → ℝ} {a b c η : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hc : ∀ x ∈ Icc a b, g' x ≤ -c) (hc₀ : 0 < c) (hη : 0 ≤ η) :
    volume {x ∈ Icc a b | |g x| ≤ η} ≤ ENNReal.ofReal (2 * η / c) := by
  simpa only [abs_neg] using volume_real_sublevel_of_deriv_ge
    (g := fun x ↦ -g x) (g' := fun x ↦ -g' x) (a := a) (b := b) (c := c)
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ by linarith only [hc x hx]) hc₀ hη

end ExponentialGraph
