/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonMaximality

/-!
# Solomon's apex has no clopen neighbourhood basis

The supremum of the gaps in a clopen set's real trace lies strictly inside the
unit interval. Reflecting gaps approaching this supremum into the dense side
contradicts maximal almost-disjointness and the cofinite middle neighbourhoods.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Filter
open TopologyByExample.SolomonSystem.Space

namespace TopologyByExample.Solomon

/-- A clopen apex neighbourhood cannot be confined to the upper half of the levels. -/
theorem not_clopen_apex_upper_half {U : Set SolomonScattered} (hU : IsClopen U)
    (haU : apex ∈ U) (hhalf : U ⊆ height ⁻¹' Ioi (1 / 2 : ℝ)) : False := by
  let A := trace U
  let D := Ioo (0 : ℝ) 1 \ closure A
  have hAhalf : closure A ⊆ Ici (1 / 2 : ℝ) := by
    apply closure_minimal _ isClosed_Ici
    rintro x ⟨y, hy, rfl⟩
    exact (hhalf hy).le
  have hquarter : (1 / 4 : ℝ) ∈ D :=
    ⟨⟨by norm_num, by norm_num⟩, fun h ↦ by have := hAhalf h; norm_num at this⟩
  have hDne : D.Nonempty := ⟨_, hquarter⟩
  obtain ⟨a, ha, haU'⟩ := hU.isOpen.2 haU
  let b : ℝ := max a (1 / 2)
  have hb : b < 1 := max_lt ha (by norm_num)
  have hDb : ∀ x ∈ D, x ≤ b := by
    intro x hx
    by_contra hxb
    have hxU : isolated (d := system) ⟨x, hx.1⟩ ∈ U :=
      haU' _ ((le_max_left a (1 / 2)).trans_lt (lt_of_not_ge hxb))
    exact hx.2 (subset_closure (mem_trace.mpr hxU))
  have hbounded : BddAbove D := ⟨b, hDb⟩
  let t : ℝ := sSup D
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
    (le_csSup hbounded hquarter)
  have ht1 : t < 1 := (csSup_le hDne hDb).trans_lt hb
  have hDopen : IsOpen D := isOpen_Ioo.inter isClosed_closure.isOpen_compl
  have hDlt : ∀ x ∈ D, x < t := by
    intro x hx
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hDopen x hx
    have hyD : x + ε / 2 ∈ D := by
      apply hεD
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |x + ε / 2 - x| = ε / 2 := by rw [show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (by positivity)]
      rw [habs]
      linarith
    have hyt := le_csSup hbounded hyD
    dsimp [t]
    linarith
  have hright : Ioo t 1 ⊆ closure A := by
    intro x hx
    by_contra hxA
    have hxD : x ∈ D := ⟨⟨ht0.trans hx.1, hx.2⟩, hxA⟩
    exact (not_lt_of_ge (le_csSup hbounded hxD)) hx.1
  let r : SolomonInterval := ⟨t, ht0, ht1⟩
  have hbad : ∀ l < (r : ℝ), ∃ x ∈ {x | x ∉ A ∧ reflect r x ∈ A},
      l < x ∧ x < r := by
    intro l hl
    let k : ℝ := max l (2 * t - 1)
    have hk : k < t := max_lt hl (by linarith)
    obtain ⟨y, hyD, hky⟩ := exists_lt_of_lt_csSup hDne hk
    have hyt : y < t := hDlt y hyD
    let W : Set ℝ := D ∩ Ioo k t
    let V : Set ℝ := reflect t ⁻¹' W
    have hW : IsOpen W := hDopen.inter isOpen_Ioo
    have hV : IsOpen V := hW.preimage (continuous_const.sub continuous_id)
    have hyV : reflect t y ∈ V := by simpa [V] using (show y ∈ W from ⟨hyD, hky, hyt⟩)
    have hyC : reflect t y ∈ closure A := by
      apply hright
      have hk2 : 2 * t - 1 ≤ k := le_max_right _ _
      dsimp [reflect]
      constructor <;> linarith
    obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hyC V hV hyV
    have hzW : reflect t z ∈ W := hzV
    refine ⟨reflect t z, ⟨?_, ?_⟩, ?_, hzW.2.2⟩
    · exact fun h ↦ hzW.1.2 (subset_closure h)
    · simpa [r] using hzA
    · exact (le_max_left _ _).trans_lt hzW.2.1
  obtain ⟨s, hs, hsB⟩ := exists_leftSequence_subset hbad
  obtain ⟨q, hq, hqs⟩ := family_meets hs
  let m : Middle := ⟨r, ⟨q, hq⟩⟩
  by_cases hm : middle (d := system) m ∈ U
  · apply hqs
    apply (finite_support_diff_trace hU.isOpen hm).subset
    intro x hx
    exact ⟨Or.inl hx.1, (hsB hx.2).1⟩
  · apply hqs.image (reflect_injective r).injOn
    apply (finite_support_diff_trace hU.isClosed.isOpen_compl hm).subset
    rintro x ⟨y, hy, rfl⟩
    refine ⟨Or.inr ⟨y, hy.1, rfl⟩, ?_⟩
    rw [trace_compl]
    exact fun h ↦ h.2 (hsB hy.2).2

/-- Solomon's scattered space does not have a basis of clopen sets. -/
theorem not_zeroDimensionalSpace : ¬ ZeroDimensionalSpace SolomonScattered := by
  intro h
  let := h
  have hV : IsOpen (height ⁻¹' Ioi (1 / 2 : ℝ) : Set SolomonScattered) :=
    isOpen_Ioi.preimage continuous_height
  obtain ⟨U, hU, haU, hUV⟩ := exists_isClopen_mem_of_isOpen hV
    (show (apex : SolomonScattered) ∈ height ⁻¹' Ioi (1 / 2 : ℝ) by
      change (1 / 2 : ℝ) < 1
      norm_num)
  exact not_clopen_apex_upper_half hU haU hUV

end TopologyByExample.Solomon
