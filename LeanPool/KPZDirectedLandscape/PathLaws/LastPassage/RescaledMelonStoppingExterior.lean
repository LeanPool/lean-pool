/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppingDomainChoice

/-! The exterior sigma field of a stopping domain. -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.DL

/-- The stopped exterior field used in Corwin–Hammond Lemma 2.5 and §6 (57).
Definition 2.4 supplies the deterministic exterior observation and the
stopping-domain condition. Lean constructs the stopped field by testing each
event on deterministic containment events. -/
@[instance_reducible] def rescaledMelonStoppingExterior {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) where
  MeasurableSet' S := ∀ l r, A < l → l < r → r < B →
    MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
      inferInstance] (S ∩ {X | left X ≤ l ∧ r ≤ right X})
  measurableSet_empty := by
    intro l r hl hlr hr
    rw [empty_inter]
    exact @MeasurableSet.empty _ (MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
      inferInstance)
  measurableSet_compl := by
    intro S hS l r hl hlr hr
    -- Subtract the restricted event from the deterministic containment event.
    have h := (hstop l r hl hlr hr).diff (hS l r hl hlr hr)
    convert h using 1; ext X; simp [and_comm]
  measurableSet_iUnion := by
    intro S hS l r hl hlr hr
    -- Intersections distribute over the countable union.
    have h := MeasurableSet.iUnion (fun n => hS n l r hl hlr hr)
    convert h using 1; ext X; simp [and_comm]

/-- The event criterion of the Lean stopped field used in Corwin–Hammond §6
(57). An event is tested on each deterministic containment event. -/
theorem rescaledMelonStoppingExterior_measurableSet {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (S : Set (Fin (N + 1) → C(Set.Icc A B, ℝ))) :
    MeasurableSet[rescaledMelonStoppingExterior I A B left right hstop] S ↔
      ∀ l r, A < l → l < r → r < B →
        MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
          inferInstance] (S ∩ {X | left X ≤ l ∧ r ≤ right X}) := Iff.rfl

/-- The rational cover of each nonempty stopping interval gives the Borel
inclusion needed for Corwin–Hammond Lemma 2.5. Lean supplies this derivation. -/
theorem rescaledMelonStoppingExterior_le {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    rescaledMelonStoppingExterior I A B left right hstop ≤ (inferInstance : MeasurableSpace (Fin (N
      + 1) → C(Set.Icc A B, ℝ))) := by
  intro S hS
  -- The Lean stopped-field criterion makes each deterministic restriction
  -- measurable in the corresponding subwindow observation field.
  let E : ℚ × ℚ → Set (Fin (N + 1) → C(Set.Icc A B, ℝ)) := fun t =>
    if A < (t.1 : ℝ) ∧ (t.1 : ℝ) < (t.2 : ℝ) ∧ (t.2 : ℝ) < B then
      S ∩ {X | left X ≤ t.1 ∧ (t.2 : ℝ) ≤ right X} else ∅
  -- Each rational containment piece is measurable in the full path field.
  have hE : ∀ t, MeasurableSet (E t) := by
    intro t
    dsimp [E]
    split_ifs with ht
    · exact (measurable_iff_comap_le.mp
        (measurable_rescaledMelonSubwindowObserve I A B t.1 t.2))
        _ (hS t.1 t.2 ht.1 ht.2.1 ht.2.2)
    · exact MeasurableSet.empty
  -- Choose two rationals strictly inside each guarded random interval.
  have heq : S = ⋃ t, E t := by
    ext X
    simp only [mem_iUnion]
    constructor
    · intro hX
      obtain ⟨a, ha, har⟩ := exists_rat_btwn (max_lt ((hguard X).1.trans (hguard X).2.1) (hguard
        X).2.1)
      obtain ⟨b, hab, hbr⟩ := exists_rat_btwn har
      have ht : A < (a : ℝ) ∧ (a : ℝ) < (b : ℝ) ∧ (b : ℝ) < B :=
        ⟨lt_of_le_of_lt (le_max_left _ _) ha, hab, hbr.trans (hguard X).2.2⟩
      refine ⟨(a, b), ?_⟩
      simp only [E, ht]
      exact ⟨hX, (lt_of_le_of_lt (le_max_right _ _) ha).le, hbr.le⟩
    · rintro ⟨t, ht⟩
      dsimp [E] at ht
      split_ifs at ht
      · exact ht.1
      · exact False.elim ht
  rw [heq]
  exact MeasurableSet.iUnion hE

/-- Lean derives deterministic exterior measurability of the containment
indicator of a stopped exterior test for the dyadic summands of
Corwin–Hammond §6 (57). -/
theorem rescaledMelonStoppingExterior_indicator {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (H : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hH : Measurable[rescaledMelonStoppingExterior I A B left right hstop] H)
    (l r : ℝ) (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) :
    Measurable[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
      inferInstance] (Set.indicator {X | left X ≤ l ∧ r ≤ right X} H) := by
  classical
  by_cases hboundary : l = A ∨ r = B
  · -- At an enclosing boundary the containment event is empty.
    have hempty : {X | left X ≤ l ∧ r ≤ right X} = ∅ := by
      ext X
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hleft hright
      rcases hboundary with h | h
      · exact (not_le_of_gt (h ▸ (hguard X).1)) hleft
      · exact (not_le_of_gt (h ▸ (hguard X).2)) hright
    simp [hempty]
  · have hAl : A < l := lt_of_le_of_ne hl (Ne.symm (fun h => hboundary (Or.inl h)))
    have hrB : r < B := lt_of_le_of_ne hr (fun h => hboundary (Or.inr h))
    let E := {X | left X ≤ l ∧ r ≤ right X}
    have hE := hstop l r hAl hlr hrB
    -- The preimage is first stopped-measurable; intersecting with E applies
    -- the event criterion and makes it deterministic-exterior measurable.
    intro T hT
    have hpiece : MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve I A B l r) inferInstance] (H ⁻¹' T ∩ E) :=
      hH hT l r hAl hlr hrB
    by_cases hzero : (0 : ℝ) ∈ T
    · have heq : (E.indicator H) ⁻¹' T = (H ⁻¹' T ∩ E) ∪ Eᶜ := by
        -- Outside E the indicator is zero, so membership is decided by hzero.
        ext X
        by_cases hx : X ∈ E <;> simp [hx, hzero]
      rw [heq]
      exact hpiece.union hE.compl
    · have heq : (E.indicator H) ⁻¹' T = H ⁻¹' T ∩ E := by
        -- Since zero is excluded from T, no point outside E enters the preimage.
        ext X
        by_cases hx : X ∈ E <;> simp [hx, hzero]
      rw [heq]
      exact hpiece

/-- Lean derives stopped exterior measurability of the left endpoint for
Corwin–Hammond Lemma 2.5 using the containment tests from Definition 2.4. -/
theorem rescaledMelonStoppingExterior_left_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    Measurable[rescaledMelonStoppingExterior I A B left right hstop] left := by
  refine measurable_of_Iic (fun p => ?_)
  rw [rescaledMelonStoppingExterior_measurableSet]
  intro l r hl hlr hr
  by_cases hp : p ≤ A
  · have hempty : (left ⁻¹' Set.Iic p) ∩ {X | left X ≤ l ∧ r ≤ right X} = ∅ := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      rintro ⟨hleft, _⟩
      exact (not_le_of_gt (hguard X).1) (hleft.trans hp)
    rw [hempty]
    exact @MeasurableSet.empty _
      (MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r) inferInstance)
  · have hpA : A < p := lt_of_not_ge hp
    -- Intersecting the cap {left ≤ p} with E replaces its left cap by min p l.
    have heq : (left ⁻¹' Set.Iic p) ∩ {X | left X ≤ l ∧ r ≤ right X} =
        {X | left X ≤ min p l ∧ r ≤ right X} := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, le_min_iff]
      tauto
    rw [heq]
    exact (rescaledMelonSubwindowObserve_comap_mono I A B l r (min p l) r
      (min_le_right p l) le_rfl) _
      (hstop (min p l) r (lt_min hpA hl)
        ((min_le_right p l).trans_lt hlr) hr)

/-- Lean derives stopped exterior measurability of the right endpoint for
Corwin–Hammond Lemma 2.5 using the containment tests from Definition 2.4. -/
theorem rescaledMelonStoppingExterior_right_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    Measurable[rescaledMelonStoppingExterior I A B left right hstop] right := by
  refine measurable_of_Ici (fun p => ?_)
  rw [rescaledMelonStoppingExterior_measurableSet]
  intro l r hl hlr hr
  by_cases hp : B ≤ p
  · have hempty : (right ⁻¹' Set.Ici p) ∩ {X | left X ≤ l ∧ r ≤ right X} = ∅ := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      rintro ⟨hright, _⟩
      exact (not_le_of_gt (hguard X).2) (hp.trans hright)
    rw [hempty]
    exact @MeasurableSet.empty _
      (MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r) inferInstance)
  · have hpB : p < B := lt_of_not_ge hp
    -- Intersecting the cap {p ≤ right} with E replaces its right cap by max p r.
    have heq : (right ⁻¹' Set.Ici p) ∩ {X | left X ≤ l ∧ r ≤ right X} =
        {X | left X ≤ l ∧ max p r ≤ right X} := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq, max_le_iff]
      tauto
    rw [heq]
    exact (rescaledMelonSubwindowObserve_comap_mono I A B l r l (max p r)
      le_rfl (le_max_right p r)) _
      (hstop l (max p r) hl (hlr.trans_le (le_max_right p r)) (max_lt hpB hr))

end PathLaws.DL
