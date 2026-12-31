/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonDyadicStoppingGibbs

/-! Exterior measurability for stopping domains. -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.DL

/-- Shrinking a resampling interval reveals the exterior of the original interval.
Source: `rescaledMelonSubwindowObserve`, Corwin–Hammond Definition 2.4. -/
theorem rescaledMelonSubwindowObserve_comap_mono {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B L R l r : ℝ)
    (hl : l ≤ L) (hr : R ≤ r) :
    MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r) inferInstance ≤
      MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B L R) inferInstance := by
  -- Restrict selected exterior paths; retain the complementary rows unchanged.
  let S := ↥((Set.Iic L ∪ Set.Ici R) ∩ Set.Icc A B)
  let T := ↥((Set.Iic l ∪ Set.Ici r) ∩ Set.Icc A B)
  let f : T → S := fun t => ⟨t.val, (by
    rcases t.property.1 with h | h
    · exact Or.inl (h.trans hl)
    · exact Or.inr (hr.trans h)), t.property.2⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  let F : RescaledMelonSubwindowObservation I A B L R →
      RescaledMelonSubwindowObservation I A B l r := fun o =>
    (fun i => (o.1 i).comp ⟨f, hf⟩, o.2)
  have hF : Measurable F := by
    let : LocallyCompactSpace T :=
      ((isClosed_Iic.union isClosed_Ici).inter isClosed_Icc).locallyCompactSpace
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (ContinuousMap.measurable_eval (f t)).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact measurable_snd
  have heq : rescaledMelonSubwindowObserve I A B l r =
      F ∘ rescaledMelonSubwindowObserve I A B L R := by
    funext X
    rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hF)


/-- Strict endpoint tests are exterior measurable by rational approximation.
Source: Corwin–Hammond Definition 2.4 and Lemma 2.5, Section 6. -/
theorem rescaledMelon_stopping_strict_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B L R : ℝ) (hLR : L < R)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (p q : ℝ) (hp : p ≤ L) (hq : R ≤ q) :
    MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B L R)
      inferInstance] {X | left X < p ∧ q < right X} := by
  classical
  let m := MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B L R) inferInstance
  let E : ℚ × ℚ → Set (Fin (N + 1) → C(Set.Icc A B, ℝ)) := fun t =>
    if A < (t.1 : ℝ) ∧ (t.1 : ℝ) < p ∧ q < (t.2 : ℝ) ∧ (t.2 : ℝ) < B
    then {X | left X ≤ t.1 ∧ (t.2 : ℝ) ≤ right X} else ∅
  have hE : ∀ t, MeasurableSet[m] (E t) := by
    intro t
    dsimp [E]
    split_ifs with ht
    · apply rescaledMelonSubwindowObserve_comap_mono I A B L R t.1 t.2
        (le_trans ht.2.1.le hp) (le_trans hq ht.2.2.1.le)
      apply hstop
      · exact ht.1
      · exact lt_trans (lt_of_lt_of_le ht.2.1 hp) (lt_of_lt_of_le hLR (le_trans hq ht.2.2.1.le))
      · exact ht.2.2.2
    · exact MeasurableSet.empty
  -- Approximate the two strict inequalities by a countable union of rational tests.
  have heq : {X | left X < p ∧ q < right X} = ⋃ t, E t := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hl, hr⟩
      obtain ⟨a, ha, hap⟩ := exists_rat_btwn (max_lt ((hguard X).1.trans hl) hl)
      obtain ⟨b, hqb, hb⟩ := exists_rat_btwn (lt_min hr (hr.trans (hguard X).2))
      refine ⟨(a, b), ?_⟩
      have ht : A < (a : ℝ) ∧ (a : ℝ) < p ∧ q < (b : ℝ) ∧ (b : ℝ) < B :=
        ⟨lt_of_le_of_lt (le_max_left _ _) ha, hap, hqb,
          lt_of_lt_of_le hb (min_le_right _ _)⟩
      simp only [E, ht]
      exact ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) ha),
        le_of_lt (lt_of_lt_of_le hb (min_le_left _ _))⟩
    · rintro ⟨⟨a, b⟩, h⟩
      dsimp [E] at h
      split_ifs at h with ht
      · exact ⟨lt_of_le_of_lt h.1 ht.2.1, lt_of_lt_of_le ht.2.2.1 h.2⟩
      · exact False.elim h
  rw [heq]
  exact MeasurableSet.iUnion hE


/-- An inward rounding cell is the pullback of a measurable exterior event.
Source: Corwin–Hammond Definition 2.4 and Lemma 2.5, Section 6. -/
theorem rescaledMelon_stopping_cell {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B L R δ : ℝ) (hLR : L < R) (hδ : 0 < δ)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X}) :
    ∃ D : Set (RescaledMelonSubwindowObservation I A B L R), MeasurableSet D ∧
      {X | L - δ ≤ left X ∧ left X < L ∧ R < right X ∧ right X ≤ R + δ} =
        rescaledMelonSubwindowObserve I A B L R ⁻¹' D := by
  let m := MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B L R) inferInstance
  -- Remove the two strict overshoot events from the strict containment event.
  have hbase := rescaledMelon_stopping_strict_measurable I A B L R hLR left right hguard hstop L R
    le_rfl le_rfl
  have hleft := rescaledMelon_stopping_strict_measurable I A B L R hLR left right hguard hstop (L -
    δ) R (by linarith) le_rfl
  have hright := rescaledMelon_stopping_strict_measurable I A B L R hLR left right hguard hstop L (R
    + δ) le_rfl (by linarith)
  have hcell : MeasurableSet[m] {X | L - δ ≤ left X ∧ left X < L ∧ R < right X ∧ right X ≤ R + δ}
    := by
    have heq : {X | L - δ ≤ left X ∧ left X < L ∧ R < right X ∧ right X ≤ R + δ} =
        {X | left X < L ∧ R < right X} \ ({X | left X < L - δ ∧ R < right X} ∪
          {X | left X < L ∧ R + δ < right X}) := by
      ext X
      simp only [mem_ofPred_eq, mem_sdiff, mem_union]
      constructor
      · rintro ⟨a, b, c, d⟩
        refine ⟨⟨b, c⟩, ?_⟩
        rintro (h | h)
        · exact (not_lt_of_ge a) h.1
        · exact (not_lt_of_ge d) h.2
      · rintro ⟨⟨b, c⟩, h⟩
        have h₁ : ¬ left X < L - δ := fun hh => h (Or.inl ⟨hh, c⟩)
        have h₂ : ¬ R + δ < right X := fun hh => h (Or.inr ⟨b, hh⟩)
        exact ⟨le_of_not_gt h₁, b, c, le_of_not_gt h₂⟩
    rw [heq]
    exact hbase.diff (hleft.union hright)
  obtain ⟨D, hD, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hcell
  exact ⟨D, hD, hEq.symm⟩


/-- A finite choice whose fibers are inward cells supplies the exact measurable
pullback predicates required by `rescaledBrownianMelon_finite_stopping_gibbs`.
Source: Corwin–Hammond Lemma 2.5, Section 6. -/
theorem rescaledMelon_stopping_choice_predicates {N : ℕ} {ι : Type*}
    (I : Finset (Fin (N + 1))) (A B δ : ℝ) (hδ : 0 < δ)
    (L R : ι → ℝ) (hLR : ∀ i, L i < R i)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (choice : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ι)
    (hcells : ∀ i, {X | choice X = i} =
      {X | L i - δ ≤ left X ∧ left X < L i ∧ R i < right X ∧ right X ≤ R i + δ}) :
    ∃ D : ∀ i, Set (RescaledMelonSubwindowObservation I A B (L i) (R i)),
      (∀ i, MeasurableSet (D i)) ∧
      ∀ i, {X | choice X = i} = rescaledMelonSubwindowObserve I A B (L i) (R i) ⁻¹' D i := by
  -- Choose each cell's measurable exterior representative and rewrite its fiber.
  have hex i := rescaledMelon_stopping_cell I A B (L i) (R i) δ (hLR i) hδ left right hguard hstop
  choose D hD heq using hex
  exact ⟨D, hD, fun i => (hcells i).trans (heq i)⟩

end PathLaws.DL
