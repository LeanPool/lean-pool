/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppingExterior
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs

/-! Measurability of stopped-window boundary data. -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.DL

/-- Every complementary row belongs to the stopped exterior field, by
`rescaledMelonStoppingExterior_measurableSet` and `rescaledMelonSubwindowObserve`
(Corwin–Hammond Definition 2.4). -/
theorem rescaledMelonStoppingExterior_complement_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (i : {i // i ∉ I}) :
    Measurable[rescaledMelonStoppingExterior I A B left right hstop]
      (fun X => X i.val) := by
  -- On every containment event the complementary path is an observed coordinate.
  intro S hS l r hl hlr hr
  have hcoord : Measurable[MeasurableSpace.comap
      (rescaledMelonSubwindowObserve I A B l r) inferInstance]
      (fun X => X i.val) := by
    have hobs : Measurable[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve I A B l r) inferInstance]
        (rescaledMelonSubwindowObserve I A B l r) := measurable_iff_comap_le.mpr le_rfl
    exact (measurable_pi_apply i).comp (measurable_snd.comp hobs)
  exact (hcoord hS).inter (hstop l r hl hlr hr)

/-- A continuously varying path and window have a measurable normalized
readout, using `rescaledMelonAffineReadout` (Corwin–Hammond §6 (58)). -/
theorem measurable_rescaledMelonAffineReadout_joint {Ω : Type*} [MeasurableSpace Ω]
    {A B : ℝ} (X : Ω → C(Set.Icc A B, ℝ))
    (p : Ω → {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (hX : Measurable X) (hp : Measurable p) :
    Measurable (fun ω => rescaledMelonAffineReadout (X ω) (p ω)) := by
  -- Evaluation at each unit-window time is jointly continuous in path and clock.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have hc : Continuous (fun z : C(Set.Icc A B, ℝ) ×
      {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B} =>
        rescaledMelonAffineReadout z.1 z.2 u) := by
    change Continuous (fun z : C(Set.Icc A B, ℝ) ×
      {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B} =>
      z.1 ⟨z.2.val.1 + (z.2.val.2 - z.2.val.1) * u.val, _⟩)
    fun_prop
  exact hc.measurable.comp (hX.prodMk hp)

/-- The actual normalized lower neighbor is stopped-exterior measurable.
Source: `rescaledMelonStoppingExterior_complement_measurable`,
`rescaledMelonStoppingExterior_left_measurable` and
`rescaledMelonStoppingExterior_right_measurable` (Corwin–Hammond §6 (57)). -/
theorem rescaledMelonStoppingExterior_lowerWall_measurable {N k : ℕ}
    (hproper : k < N + 1) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    Measurable[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop]
      (fun X => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hproper).val)
        ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩) := by
  -- The endpoints and the entire complementary row are stopped-measurable.
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) := rescaledMelonStoppingExterior
    (rescaledMelonTopBlock N k) A B left right hstop
  let I := rescaledMelonTopBlock N k
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hl := rescaledMelonStoppingExterior_left_measurable I A B left right hg hstop
  have hr := rescaledMelonStoppingExterior_right_measurable I A B left right hg hstop
  have hx := rescaledMelonStoppingExterior_complement_measurable I A B left right hstop
    (rescaledMelonLowerRow hproper)
  -- Compose the actual row with the affine clock built from those endpoints.
  apply measurable_rescaledMelonAffineReadout_joint _ _ hx
  exact Measurable.subtype_mk (hl.prodMk hr)

/-- The actual normalized selected-row readout is ambient measurable, by
`rescaledMelonStoppingExterior_le` and `measurable_rescaledMelonAffineReadout_joint`
(Corwin–Hammond §6 (58)). -/
theorem rescaledMelonStoppingInterior_readout_measurable {N k : ℕ}
    (hk : k ≤ N + 1) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    Measurable (fun (X : Fin (N + 1) → C(Set.Icc A B, ℝ)) (i : Fin k) => rescaledMelonAffineReadout
      (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (hguard X).1.le, (hguard X).2.1.le, (hguard X).2.2.le⟩) := by
  -- The stopped endpoint field lies inside the ambient field.
  let I := rescaledMelonTopBlock N k
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hm := rescaledMelonStoppingExterior_le I A B left right hguard hstop
  have hl := (rescaledMelonStoppingExterior_left_measurable I A B left right hg hstop).mono hm
    le_rfl
  have hr := (rescaledMelonStoppingExterior_right_measurable I A B left right hg hstop).mono hm
    le_rfl
  -- Evaluate each selected ambient row along the measurable affine clock.
  apply Measurable.of_eval
  intro i
  have hx : Measurable (fun X : Fin (N + 1) → C(Set.Icc A B, ℝ) =>
      X (rescaledMelonTopRow hk i).val) := measurable_pi_apply _
  apply measurable_rescaledMelonAffineReadout_joint _ _ hx
  exact Measurable.subtype_mk (hl.prodMk hr)

/-- Selected rows at the actual left stopping endpoint are measurable in the
stopped field. Source: `rescaledMelonStoppingExterior_indicator` and
`rescaledMelonSubwindowObserve` (Corwin–Hammond Definition 2.4). -/
theorem rescaledMelonStoppingExterior_leftValue_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (i : {i // i ∈ I}) :
    Measurable[rescaledMelonStoppingExterior I A B left right hstop]
      (fun X => X i.val ⟨left X, (hguard X).1.le,
        ((hguard X).2.1.trans (hguard X).2.2).le⟩) := by
  classical
  intro S hS l r hl hlr hr
  let E := {X | left X ≤ l ∧ r ≤ right X}
  let m := MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r) inferInstance
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) := m
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hleft := rescaledMelonStoppingExterior_left_measurable I A B left right hg hstop
  have ht : Measurable (E.indicator left) :=
    rescaledMelonStoppingExterior_indicator I A B left right hg hstop left hleft l r hl.le hlr hr.le
  -- Clip the endpoint to the observed left exterior; on E clipping is inactive.
  let t := fun X => max A (min l (E.indicator left X))
  have ht' : Measurable t := measurable_const.max (measurable_const.min ht)
  have htA (X) : A ≤ t X := le_max_left _ _
  have htl (X) : t X ≤ l := max_le hl.le (min_le_left _ _)
  have htB (X) : t X ≤ B := (htl X).trans (hlr.le.trans hr.le)
  let T := ↥((Set.Iic l ∪ Set.Ici r) ∩ Set.Icc A B)
  let : LocallyCompactSpace T :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  let y : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → T :=
    fun X => ⟨t X, Or.inl (htl X), htA X, htB X⟩
  have hy : Measurable y := Measurable.subtype_mk ht'
  have hobs : Measurable (rescaledMelonSubwindowObserve I A B l r) :=
    measurable_iff_comap_le.mpr le_rfl
  have hrow : Measurable (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp hobs)
  have heval : Measurable (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i (y X)) := by
    exact continuous_eval.measurable.comp (hrow.prodMk hy)
  have heq : (fun X => X i.val ⟨left X, (hguard X).1.le,
      ((hguard X).2.1.trans (hguard X).2.2).le⟩) ⁻¹' S ∩ E =
      (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i (y X)) ⁻¹' S ∩ E := by
    ext X
    simp only [mem_inter_iff, mem_preimage]
    by_cases hX : X ∈ E
    · have he : t X = left X := by
        simp [t, Set.indicator_of_mem hX, min_eq_right hX.1, max_eq_right (hguard X).1.le]
      simp [hX, rescaledMelonSubwindowObserve, y, he]
    · simp [hX]
  rw [heq]
  exact (heval hS).inter (hstop l r hl hlr hr)

/-- Selected rows at the actual right stopping endpoint are measurable in the
stopped field. Source: `rescaledMelonStoppingExterior_indicator` and
`rescaledMelonSubwindowObserve` (Corwin–Hammond Definition 2.4). -/
theorem rescaledMelonStoppingExterior_rightValue_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (i : {i // i ∈ I}) :
    Measurable[rescaledMelonStoppingExterior I A B left right hstop]
      (fun X => X i.val ⟨right X, ((hguard X).1.trans (hguard X).2.1).le,
        (hguard X).2.2.le⟩) := by
  classical
  intro S hS l r hl hlr hr
  let E := {X | left X ≤ l ∧ r ≤ right X}
  let m := MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r) inferInstance
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) := m
  have hg : ∀ X, A < left X ∧ right X < B := fun X => ⟨(hguard X).1, (hguard X).2.2⟩
  have hright := rescaledMelonStoppingExterior_right_measurable I A B left right hg hstop
  have ht : Measurable (E.indicator right) :=
    rescaledMelonStoppingExterior_indicator I A B left right hg hstop right hright l r hl.le hlr
      hr.le
  -- Clip the endpoint to the observed right exterior; on E clipping is inactive.
  let t := fun X => min B (max r (E.indicator right X))
  have ht' : Measurable t := measurable_const.min (measurable_const.max ht)
  have htr (X) : r ≤ t X := le_min hr.le (le_max_left _ _)
  have htA (X) : A ≤ t X := (hl.le.trans (hlr.le.trans (htr X)))
  have htB (X) : t X ≤ B := min_le_left _ _
  let T := ↥((Set.Iic l ∪ Set.Ici r) ∩ Set.Icc A B)
  let : LocallyCompactSpace T :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
  let y : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → T :=
    fun X => ⟨t X, Or.inr (htr X), htA X, htB X⟩
  have hy : Measurable y := Measurable.subtype_mk ht'
  have hobs : Measurable (rescaledMelonSubwindowObserve I A B l r) :=
    measurable_iff_comap_le.mpr le_rfl
  have hrow : Measurable (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp hobs)
  have heval : Measurable (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i (y X)) := by
    exact continuous_eval.measurable.comp (hrow.prodMk hy)
  have heq : (fun X => X i.val ⟨right X, ((hguard X).1.trans (hguard X).2.1).le,
      (hguard X).2.2.le⟩) ⁻¹' S ∩ E =
      (fun X => (rescaledMelonSubwindowObserve I A B l r X).1 i (y X)) ⁻¹' S ∩ E := by
    ext X
    simp only [mem_inter_iff, mem_preimage]
    by_cases hX : X ∈ E
    · have he : t X = right X := by
        simp [t, Set.indicator_of_mem hX, max_eq_right hX.2, min_eq_right (hguard X).2.2.le]
      simp [hX, rescaledMelonSubwindowObserve, y, he]
    · simp [hX]
  rw [heq]
  exact (heval hS).inter (hstop l r hl hlr hr)

/-- The vectors of selected starting and finishing values are stopped-exterior
measurable, by `rescaledMelonStoppingExterior_leftValue_measurable` and
`rescaledMelonStoppingExterior_rightValue_measurable` (Corwin–Hammond §6 (57)). -/
theorem rescaledMelonStoppingExterior_endpointVectors_measurable {N k : ℕ}
    (hk : k ≤ N + 1) (A B : ℝ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ left X < right X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    Measurable[rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop]
      (fun X => (fun i : Fin k => X (rescaledMelonTopRow hk i).val
        ⟨left X, (hguard X).1.le, ((hguard X).2.1.trans (hguard X).2.2).le⟩,
        fun i : Fin k => X (rescaledMelonTopRow hk i).val
        ⟨right X, ((hguard X).1.trans (hguard X).2.1).le, (hguard X).2.2.le⟩)) := by
  -- Assemble the two finite vectors from their stopped-measurable coordinates.
  let : MeasurableSpace (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
    rescaledMelonStoppingExterior (rescaledMelonTopBlock N k) A B left right hstop
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i
  · exact rescaledMelonStoppingExterior_leftValue_measurable _ A B left right hguard hstop _
  · exact rescaledMelonStoppingExterior_rightValue_measurable _ A B left right hguard hstop _

end PathLaws.DL
