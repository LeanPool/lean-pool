/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonFamilies

/-!
# Consequences of maximality in Solomon's construction

Containing an entire middle fibre forces an open set's isolated trace to contain
an ordinary deleted neighbourhood of the level. No continuity is asserted for
the inclusion of the usual interval into the isolated stratum.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Filter
open TopologyByExample.SolomonSystem.Space

namespace TopologyByExample.Solomon

/-- The isolated trace, viewed in the usual real line. -/
def trace (U : Set SolomonScattered) : Set ℝ :=
  (fun x : SolomonInterval ↦ (x : ℝ)) '' (isolated ⁻¹' U)

/-- Membership of an interval point in the real trace. -/
@[simp] theorem mem_trace {U : Set SolomonScattered} {x : SolomonInterval} :
    (x : ℝ) ∈ trace U ↔ isolated x ∈ U := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The trace lies in the isolated interval. -/
theorem trace_subset (U : Set SolomonScattered) : trace U ⊆ Ioo 0 1 := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

/-- The trace of a complement is the relative complement in the isolated interval. -/
theorem trace_compl (U : Set SolomonScattered) : trace Uᶜ = Ioo 0 1 \ trace U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun h ↦ hy (mem_trace.mp h)⟩
  · rintro ⟨hxI, hxU⟩
    exact ⟨⟨x, hxI⟩, fun h ↦ hxU (mem_trace.mpr h), rfl⟩

/-- Openness at a middle point gives a cofinite subset of its real support. -/
theorem finite_support_diff_trace {U : Set SolomonScattered} (hU : IsOpen U)
    {a : Middle} (ha : middle a ∈ U) : (realSupport a.1 a.2 \ trace U).Finite := by
  apply ((hU.1 a ha).image (fun x : SolomonInterval ↦ (x : ℝ))).subset
  intro x hx
  have hxI := (family_leftSequence a.2.property).support_bounds.1 hx.1
  refine ⟨⟨x, hxI⟩, ⟨hx.1, ?_⟩, rfl⟩
  exact fun h ↦ hx.2 (mem_trace.mpr h)

/-- A set approaching a level from below contains a permitted increasing sequence. -/
theorem exists_leftSequence_subset {r : SolomonInterval} {B : Set ℝ}
    (hB : ∀ a < (r : ℝ), ∃ x ∈ B, a < x ∧ x < r) :
    ∃ s, LeftSequence r s ∧ s ⊆ B := by
  let l : ℝ := r - min (r : ℝ) (1 - r)
  have hl : l < r := by
    have hm : 0 < min (r : ℝ) (1 - r) := lt_min r.property.1 (sub_pos.mpr r.property.2)
    dsimp [l]
    linarith
  let C : Set ℝ := B ∩ Ioo l r
  have hne : C.Nonempty := by
    obtain ⟨x, hx, hlx, hxr⟩ := hB l hl
    exact ⟨x, hx, hlx, hxr⟩
  have hlub : IsLUB C (r : ℝ) := by
    constructor
    · exact fun x hx ↦ hx.2.2.le
    · intro b hb
      by_contra hbr
      obtain ⟨x, hxB, hmax, hxr⟩ := hB (max l b) (max_lt hl (lt_of_not_ge hbr))
      have hxC : x ∈ C := ⟨hxB, (le_max_left _ _).trans_lt hmax, hxr⟩
      exact (not_lt_of_ge (hb hxC)) ((le_max_right _ _).trans_lt hmax)
  obtain ⟨u, hu, _, hut, huC⟩ := hlub.exists_seq_strictMono_tendsto_of_notMem
    (fun h ↦ (lt_irrefl (r : ℝ)) h.2.2) hne
  exact ⟨range u, ⟨u, hu, fun n ↦ (huC n).2, hut, rfl⟩,
    by rintro x ⟨n, rfl⟩; exact (huC n).1⟩

/-- Containing the full middle fibre forces a left interval into the isolated trace. -/
theorem exists_left_interval_subset_trace {U : Set SolomonScattered} (hU : IsOpen U)
    (r : SolomonInterval) (hf : ∀ s : family r, middle (d := system) ⟨r, s⟩ ∈ U) :
    ∃ l : ℝ, l < r ∧ Ioo l (r : ℝ) ⊆ trace U := by
  by_contra hn
  have hbad : ∀ l < (r : ℝ), ∃ x ∈ (trace U)ᶜ, l < x ∧ x < r := by
    intro l hl
    have hnot : ¬ Ioo l (r : ℝ) ⊆ trace U := fun h ↦ hn ⟨l, hl, h⟩
    obtain ⟨x, hx, hxU⟩ := not_subset.mp hnot
    exact ⟨x, hxU, hx⟩
  obtain ⟨s, hs, hsB⟩ := exists_leftSequence_subset hbad
  obtain ⟨t, ht, hts⟩ := family_meets hs
  have hfin := finite_support_diff_trace hU (hf ⟨t, ht⟩)
  apply hts
  apply hfin.subset
  intro x hx
  exact ⟨Or.inl hx.1, hsB hx.2⟩

/-- Reflection interchanges the two sides of its level. -/
@[simp] theorem reflect_reflect (r x : ℝ) : reflect r (reflect r x) = x := by
  dsimp [reflect]
  ring

/-- The full middle fibre also forces a right interval into the isolated trace. -/
theorem exists_right_interval_subset_trace {U : Set SolomonScattered} (hU : IsOpen U)
    (r : SolomonInterval) (hf : ∀ s : family r, middle (d := system) ⟨r, s⟩ ∈ U) :
    ∃ b : ℝ, (r : ℝ) < b ∧ Ioo (r : ℝ) b ⊆ trace U := by
  by_contra hn
  have hbad : ∀ l < (r : ℝ),
      ∃ x ∈ {x | reflect r x ∉ trace U}, l < x ∧ x < r := by
    intro l hl
    have hnot : ¬ Ioo (r : ℝ) (2 * r - l) ⊆ trace U :=
      fun h ↦ hn ⟨2 * r - l, by linarith, h⟩
    obtain ⟨x, hx, hxU⟩ := not_subset.mp hnot
    refine ⟨reflect r x, by simpa using hxU, ?_, ?_⟩ <;> dsimp [reflect] <;> linarith [hx.1, hx.2]
  obtain ⟨s, hs, hsB⟩ := exists_leftSequence_subset hbad
  obtain ⟨t, ht, hts⟩ := family_meets hs
  have hfin := finite_support_diff_trace hU (hf ⟨t, ht⟩)
  apply hts.image (reflect_injective r).injOn
  apply hfin.subset
  rintro x ⟨y, hy, rfl⟩
  exact ⟨Or.inr ⟨y, hy.1, rfl⟩, hsB hy.2⟩

/-- A whole middle fibre forces a genuinely deleted ordinary neighbourhood into the trace. -/
theorem exists_deleted_interval_subset_trace {U : Set SolomonScattered} (hU : IsOpen U)
    (r : SolomonInterval) (hf : ∀ s : family r, middle (d := system) ⟨r, s⟩ ∈ U) :
    ∃ l b : ℝ, l < r ∧ (r : ℝ) < b ∧ Ioo l b \ {(r : ℝ)} ⊆ trace U := by
  obtain ⟨l, hl, hlU⟩ := exists_left_interval_subset_trace hU r hf
  obtain ⟨b, hb, hbU⟩ := exists_right_interval_subset_trace hU r hf
  refine ⟨l, b, hl, hb, ?_⟩
  intro x hx
  rcases lt_or_gt_of_ne hx.2 with hxr | hrx
  · exact hlU ⟨hx.1.1, hxr⟩
  · exact hbU ⟨hrx, hx.1.2⟩

/-- A full middle fibre puts its level in the closure of the ordinary trace's interior. -/
theorem mem_closure_interior_trace {U : Set SolomonScattered} (hU : IsOpen U)
    (r : SolomonInterval) (hf : ∀ s : family r, middle (d := system) ⟨r, s⟩ ∈ U) :
    (r : ℝ) ∈ closure (interior (trace U)) := by
  obtain ⟨l, hl, hlU⟩ := exists_left_interval_subset_trace hU r hf
  apply closure_mono (interior_maximal hlU isOpen_Ioo)
  rw [closure_Ioo hl.ne]
  exact ⟨hl.le, le_rfl⟩

end TopologyByExample.Solomon
