/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Upper

/-! # Consequences for Carbery's and Green's questions

The ratio of the extremal area to the squared density tends to zero from the
right. The upper construction realizes the same estimate by an open set of
positive, prescribed measure, so it also refutes Green's open - set version.
-/

public section
open Filter Set MeasureTheory Real
open scoped Topology

namespace Carbery

private theorem triple_log_prefactor :
    Tendsto (fun α : ℝ ↦ 100000 / log (log (log (1 / α)))) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_log_atTop.comp
  apply tendsto_log_atTop.comp
  apply tendsto_log_atTop.comp
  change Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] 0) atTop
  simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

private theorem small_densities : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α < smallDensity :=
  (show ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds smallDensity_pos))

/-- The normalized extremal rectangle area vanishes at positive densities tending to zero. -/
theorem extremal_ratio_tendsto_zero :
    Tendsto (fun α : ℝ ↦ extremalArea α / α ^ 2) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds triple_log_prefactor
  · filter_upwards [small_densities] with α hα
    obtain ⟨E, ho, hs, he, _⟩ := upper_open hα.1 hα.2
    apply div_nonneg _ (sq_nonneg α)
    unfold extremalArea
    refine le_csInf ⟨maxRectangleArea E, E, ho.measurableSet.nullMeasurableSet,
      hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self), he, rfl⟩ ?_
    rintro _ ⟨S, _, hin, _, rfl⟩
    exact maxRectangleArea_nonneg hin
  · filter_upwards [small_densities] with α hα
    obtain ⟨E, ho, hs, he, hb⟩ := upper_open hα.1 hα.2
    have h := extremalArea_le ho.measurableSet.nullMeasurableSet
      (hs.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    rw [he] at h
    exact (div_le_iff₀ (sq_pos_of_pos hα.1)).2 ((h.trans hb).trans_eq (by ring))

/-- For every positive constant some nonempty open set violates that constant's bound. -/
theorem open_counterexample {c : ℝ} (hc : 0 < c) :
    ∃ E : Set (ℝ × ℝ), IsOpen E ∧ E ⊆ Icc 0 1 ×ˢ Icc 0 1 ∧ E.Nonempty ∧
      maxRectangleArea E < c * (volume E).toReal ^ 2 := by
  obtain ⟨α, ⟨ha, hs⟩, hcα⟩ :=
    (small_densities.and (triple_log_prefactor.eventually_lt_const hc)).exists
  obtain ⟨E, ho, hin, he, hb⟩ := upper_open ha hs
  have hne : E.Nonempty := by
    by_contra! hn
    rw [hn] at he
    simp [← he] at ha
  refine ⟨E, ho, hin.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self), hne, ?_⟩
  rw [he]
  exact hb.trans_lt ((show 100000 * α ^ 2 / log (log (log (1 / α))) =
    (100000 / log (log (log (1 / α)))) * α ^ 2 by ring) ▸
      mul_lt_mul_of_pos_right hcα (sq_pos_of_pos ha))

end Carbery

/-- Negation of Green's Problem 85. The positive proposition is from
`FormalConjectures / GreensOpenProblems / 85.lean`, copyright 2026 The Formal
Conjectures Authors, Apache - 2.0. -/
theorem not_green_85 :
    ¬ (∃ c > 0, ∀ A : Set (ℝ × ℝ),
      IsOpen A →
      A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
      A.Nonempty →
      let α := (volume A).toReal
      ∃ x₁ x₂ y₁ y₂,
        {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
        c * α ^ 2 ≤ |x₁ - x₂| * |y₁ - y₂|) := by
  rintro ⟨c, hc, universal⟩
  obtain ⟨E, ho, hs, hne, hb⟩ := Carbery.open_counterexample hc
  obtain ⟨x₁, x₂, y₁, y₂, hm, ha⟩ := universal E ho hs hne
  exact (not_lt_of_ge (ha.trans (Carbery.area_le_maxRectangleArea hs hm))) hb
