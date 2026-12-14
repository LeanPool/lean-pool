/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.RectifiablePrisms
public import LeanPool.OpaqueSets.Infimum

/-! Exact finite-rectangle formulation of the unrestricted barrier infimum. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory
open scoped ENNReal BigOperators

theorem rectifiable_rectangle_union {k d : ℕ} {ι : Type*} [Countable ι]
    (F : ι → Set (Space d))
    (hf : ∀ i, ∃ (f : Space k → Space d) (w : Fin k → ℝ),
      Isometry f ∧ F i = f '' coordinateRectangle w) :
    Rectifiable k (⋃ i, F i) := by
  classical
  choose f w hiso he using hf
  have hm (i : ι) : MeasurableSet (F i) := by
    rw [he i]
    exact ((coordinateRectangle_compact _).image (hiso i).continuous).isClosed.measurableSet
  refine ⟨(MeasurableSet.iUnion hm).nullMeasurableSet,?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    exact ⟨fun _ => ∅, fun _ _ => 0, fun _ => ⟨0, by intro x hx; exact False.elim hx⟩, by simp⟩
  | inr h =>
    let := h
    obtain ⟨g, hg⟩ := exists_surjective_nat ι
    refine ⟨fun n => coordinateRectangle (w (g n)), fun n => f (g n),
      fun n => ⟨1, (hiso (g n)).lipschitzWith.lipschitzOnWith⟩,?_⟩
    have hc : (⋃ i, F i) ⊆ ⋃ n, f (g n) '' coordinateRectangle (w (g n)) := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, rfl⟩ := hg i
      exact mem_iUnion.mpr ⟨n, (he (g n)) ▸ hi⟩
    rw [Set.sdiff_eq_empty.mpr hc, measure_empty]

/-- In every dimension at least two, finite rectangular faces have exactly the
same infimal summed cost as arbitrary rectifiable all-line barriers of a compact
set. There is no bound on the number of faces. -/
theorem rectangleInf_eq_barrierInf {m : ℕ} {K : Set (Space (m + 2))}
    (hK : IsCompact K) : rectangleInf K = barrierInf K := by
  apply le_antisymm
  · apply le_sInf
    rintro z ⟨B, hr, hb, rfl⟩
    change rectangleInf K ≤ hmeasure (m + 1) B
    by_contra! hlt
    obtain ⟨ι, I, F, hop, hf, hcost⟩ := finite_rectangular_barrier_below hK hr hb hlt
    let : Fintype ι := I
    have hi : rectangleInf K ≤ ∑ i, hmeasure (m + 1) (F i) :=
      sInf_le ⟨ι, I, F, hop, hf, rfl⟩
    exact (not_lt_of_ge hi) hcost
  · apply le_sInf
    rintro z ⟨ι, I, F, hop, hf, rfl⟩
    let : Fintype ι := I
    exact (barrierInf_le_measure (rectifiable_rectangle_union F hf) hop).trans
      (measure_iUnion_fintype_le (hmeasure (m + 1)) F)

end OpaqueSets
