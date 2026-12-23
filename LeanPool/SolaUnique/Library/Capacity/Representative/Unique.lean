/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# Quasi-everywhere uniqueness of quasi continuous functions

Two functions quasi continuous on an open set `G` that agree a.e. on `G` agree quasi everywhere
on `G` (`qe_eq_of_ae_eq`).

* `PLaplace.capacity_empty`: the empty set has capacity zero (test function `0`).
* `PR2_capacity_union_le`: `capacity p (A ∪ B) ≤ capacity p A + capacity p B`, from countable
  subadditivity (`wholeCap_iUnion_le`) applied to `A, B, ∅, ∅, …`.
* `PR2_capacity_le_of_null`: if `S ⊆ O ∪ V` with `V` open and `V \ O` Lebesgue null, then
  `capacity p S ≤ capacity p O`: a test `≥ 1` a.e. on an open `U ⊇ O` is `≥ 1` a.e. on the open
  `U ∪ V ⊇ S`, since `V \ U ⊆ V \ O` is null.
* Main proof. For `ε > 0` take exceptional open sets `O_f`, `O_h` of capacity `< ε/2` and
  `O := O_f ∪ O_h`. By continuity of `f - h` on `G \ O` (`continuousOn_iff'`), the failure set
  off `O` is `u ∩ (G \ O)` for an open `u`; put `V := u ∩ G`. Then the failure set
  `S := {x ∈ G | f x ≠ h x}` lies in `O ∪ V`, `V \ O ⊆ S` is null by the a.e. equality, and
  `capacity p S ≤ capacity p O < ε`.
-/

public section

section PR2Helpers

open MeasureTheory

namespace PLaplace.Capacity

/-- Finite subadditivity of the capacity for two sets. -/
theorem PR2_capacity_union_le {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (A B : Set (Fin n → ℝ)) :
    capacity p (A ∪ B) ≤ capacity p A + capacity p B := by
  let C : ℕ → Set (Fin n → ℝ) := fun j => if j = 0 then A else if j = 1 then B else ∅
  have hsub : A ∪ B ⊆ ⋃ j, C j := by
    rintro x (hx | hx)
    · exact Set.mem_iUnion.2 ⟨0, by simpa [C] using hx⟩
    · exact Set.mem_iUnion.2 ⟨1, by simpa [C] using hx⟩
  have hsum : ∑' j, capacity p (C j) = capacity p A + capacity p B := by
    rw [tsum_eq_sum (s := Finset.range 2) fun j hj => ?_]
    · simp [C, Finset.sum_range_succ]
    · have h0 : j ≠ 0 := by
        intro h
        simp [h] at hj
      have h1 : j ≠ 1 := by
        intro h
        simp [h] at hj
      simp [C, h0, h1, PLaplace.capacity_empty hp]
  calc capacity p (A ∪ B) ≤ capacity p (⋃ j, C j) := wholeCap_mono hp hsub
    _ ≤ ∑' j, capacity p (C j) := wholeCap_iUnion_le hp C
    _ = capacity p A + capacity p B := hsum

/-- If `S ⊆ O ∪ V` with `V` open and `V \ O` Lebesgue null, then `capacity p S ≤ capacity p O`. -/
theorem PR2_capacity_le_of_null {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S O V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hN : volume (V \ O) = 0) (hS : S ⊆ O ∪ V) :
    capacity p S ≤ capacity p O := by
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨U, hU, hOU, hwU⟩ := hw
  refine iInf₂_le w ⟨U ∪ V, hU.union hV, hS.trans (Set.union_subset_union_left V hOU), ?_⟩
  have hUV : U ∪ V ⊆ U ∪ (V \ O) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · by_cases hxO : x ∈ O
      · exact Or.inl (hOU hxO)
      · exact Or.inr ⟨hx, hxO⟩
  refine ae_restrict_of_ae_restrict_of_subset hUV ((ae_restrict_union_iff _ _ _).2 ⟨hwU, ?_⟩)
  rw [Measure.restrict_eq_zero.2 hN]
  simp

end PLaplace.Capacity

end PR2Helpers

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

/-- Two quasi continuous functions on an open set `G` that agree a.e. on `G` agree quasi
everywhere on `G`. -/
theorem qe_eq_of_ae_eq {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (G : TopologicalSpace.Opens (Fin n → ℝ)) {f h : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousOn p (G : Set (Fin n → ℝ)) f)
    (hh : IsQuasiContinuousOn p (G : Set (Fin n → ℝ)) h)
    (he : f =ᵐ[volume.restrict (G : Set (Fin n → ℝ))] h) :
    QuasiEverywhereOn p (G : Set (Fin n → ℝ)) (fun x => f x = h x) := by
  set S : Set (Fin n → ℝ) := {x | x ∈ (G : Set (Fin n → ℝ)) ∧ ¬ f x = h x} with hSdef
  -- the failure set is Lebesgue null
  have hSnull : volume S = 0 := by
    have h1 := ae_iff.1 he
    rw [Measure.restrict_apply' G.isOpen.measurableSet] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    exact ⟨hx.2, hx.1⟩
  change capacity p S = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  obtain ⟨Of, hOfo, hOfc, hfc⟩ := hf _ hε2
  obtain ⟨Oh, hOho, hOhc, hhc⟩ := hh _ hε2
  set O := Of ∪ Oh with hOdef
  have hOc : capacity p O < ENNReal.ofReal ε := by
    calc capacity p O ≤ capacity p Of + capacity p Oh := PR2_capacity_union_le hp Of Oh
      _ < ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          ENNReal.add_lt_add hOfc hOhc
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  -- continuity of `f - h` off `O`
  have hcont : ContinuousOn (fun x => f x - h x) ((G : Set (Fin n → ℝ)) \ O) :=
    (hfc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).sub
      (hhc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right))
  obtain ⟨u, huo, hu⟩ := continuousOn_iff'.1 hcont {0}ᶜ isOpen_compl_singleton
  have hmem : ∀ x, x ∈ (G : Set (Fin n → ℝ)) → x ∉ O → (f x ≠ h x ↔ x ∈ u) := by
    intro x hxG hxO
    have hx : x ∈ (fun x => f x - h x) ⁻¹' {0}ᶜ ∩ ((G : Set (Fin n → ℝ)) \ O) ↔
        x ∈ u ∩ ((G : Set (Fin n → ℝ)) \ O) := by
      rw [hu]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, sub_eq_zero] at hx
    constructor
    · intro hne
      exact (hx.1 ⟨hne, hxG, hxO⟩).1
    · intro hxu
      exact (hx.2 ⟨hxu, hxG, hxO⟩).1
  have hV : IsOpen (u ∩ (G : Set (Fin n → ℝ))) := huo.inter G.isOpen
  have hVO : (u ∩ (G : Set (Fin n → ℝ))) \ O ⊆ S := by
    rintro x ⟨⟨hxu, hxG⟩, hxO⟩
    exact ⟨hxG, (hmem x hxG hxO).2 hxu⟩
  have hSOV : S ⊆ O ∪ u ∩ (G : Set (Fin n → ℝ)) := by
    rintro x ⟨hxG, hne⟩
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr ⟨(hmem x hxG hxO).1 hne, hxG⟩
  calc capacity p S ≤ capacity p O :=
        PR2_capacity_le_of_null hV (measure_mono_null hVO hSnull) hSOV
    _ ≤ ENNReal.ofReal ε := hOc.le
    _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal

end PLaplace.Capacity

end
