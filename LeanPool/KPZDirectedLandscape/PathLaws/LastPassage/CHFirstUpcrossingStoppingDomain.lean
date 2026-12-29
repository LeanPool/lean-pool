/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppingDomainChoice

/-! # First upcrossing on a compact window -/

@[expose] public section

open Set MeasureTheory

namespace PathLaws.DL

private theorem continuous_compact_path_max {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] :
    Continuous (fun f : C(T, ℝ) => sSup (Set.range f)) := by
  -- Compare the maxima at points where each path attains its maximum.
  have hLip : LipschitzWith 1 (fun f : C(T, ℝ) => sSup (Set.range f)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    obtain ⟨u, _, hu, huf⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
      Set.univ_nonempty f.continuous.continuousOn
    obtain ⟨v, _, hv, hvg⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
      Set.univ_nonempty g.continuous.continuousOn
    simp only [Set.image_univ] at hu hv
    rw [hu, hv, Real.dist_eq]
    simp only [NNReal.coe_one, one_mul]
    apply abs_le.mpr
    constructor
    · have h := ContinuousMap.dist_apply_le_dist (f := f) (g := g) v
      rw [Real.dist_eq] at h
      have h' := (abs_le.mp h).1
      have h'' := huf v (Set.mem_univ v)
      linarith
    · have h := ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
      rw [Real.dist_eq] at h
      have h' := (abs_le.mp h).2
      have h'' := hvg u (Set.mem_univ u)
      linarith
  exact hLip.continuous

/-- The closed threshold-hit set in Corwin–Hammond Lemma 5.1. -/
def chUpcrossingHitSet {A B : ℝ} (j x : ℝ) (f : C(Set.Icc A B, ℝ)) : Set ℝ :=
  Subtype.val '' {t : Set.Icc A B | t.val ∈ Set.Icc j (j + 1) ∧ x ≤ f t}

/-- The hit set is compact, by continuity of the observed path.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chUpcrossingHitSet_compact {A B : ℝ} (j x : ℝ)
    (f : C(Set.Icc A B, ℝ)) : IsCompact (chUpcrossingHitSet j x f) := by
  -- Intersect the compact path domain with the two closed constraints.
  have hc : IsClosed {t : Set.Icc A B | t.val ∈ Set.Icc j (j + 1) ∧ x ≤ f t} :=
    (isClosed_Icc.preimage continuous_subtypeVal).inter
      (isClosed_Ici.preimage f.continuous)
  exact (isCompact_univ.of_isClosed_subset hc (subset_univ _)).image continuous_subtypeVal

/-- First closed threshold hit, with the right endpoint as the no-hit default.
Source: Corwin–Hammond Lemma 5.1. -/
noncomputable def chFirstUpcrossing {A B : ℝ} (j x : ℝ)
    (_hA : A ≤ j) (_hB : j + 1 ≤ B)
    (f : C(Set.Icc A B, ℝ)) : ℝ := by
  classical
  exact
  if (chUpcrossingHitSet j x f).Nonempty then sInf (chUpcrossingHitSet j x f) else j + 1

/-- On a hit, the first upcrossing belongs to the hit set and is its least point.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_isLeast {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B)
    (f : C(Set.Icc A B, ℝ)) (h : (chUpcrossingHitSet j x f).Nonempty) :
    IsLeast (chUpcrossingHitSet j x f) (chFirstUpcrossing j x hA hB f) := by
  -- Compactness supplies the attained infimum.
  simpa only [chFirstUpcrossing, ite_eq_left h] using (chUpcrossingHitSet_compact j x
    f).isLeast_sInf h

/-- The default and every genuine first hit lie in the search interval.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_mem_Icc {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B)
    (f : C(Set.Icc A B, ℝ)) : chFirstUpcrossing j x hA hB f ∈ Set.Icc j (j + 1) := by
  -- Split between the compact minimum and the no-hit default.
  by_cases h : (chUpcrossingHitSet j x f).Nonempty
  · obtain ⟨t, ht, he⟩ := (chFirstUpcrossing_isLeast j x hA hB f h).1
    rw [← he]
    exact ht.1
  · simp only [chFirstUpcrossing, ite_eq_right h, mem_Icc]
    constructor <;> linarith

/-- Below the cap, a first-upcrossing sublevel is exactly a hit by that time.
Source: Corwin–Hammond Definition 2.4 and Lemma 5.1. -/
theorem chFirstUpcrossing_le_iff {A B : ℝ} (j x l : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B)
    (f : C(Set.Icc A B, ℝ)) (hl : l < j + 1) :
    chFirstUpcrossing j x hA hB f ≤ l ↔
      ∃ t : Set.Icc A B, t.val ∈ Set.Icc j l ∧ x ≤ f t := by
  -- The attained minimum is a hit; conversely it precedes every hit.
  constructor
  · intro hle
    by_cases h : (chUpcrossingHitSet j x f).Nonempty
    · obtain ⟨t, ht, he⟩ := (chFirstUpcrossing_isLeast j x hA hB f h).1
      exact ⟨t, ⟨ht.1.1, by simpa only [he] using hle⟩, ht.2⟩
    · have : chFirstUpcrossing j x hA hB f = j + 1 := by
        simp only [chFirstUpcrossing, ite_eq_right h]
      linarith
  · rintro ⟨t, ht, hx⟩
    have htset : t.val ∈ chUpcrossingHitSet j x f :=
      ⟨t, ⟨⟨ht.1, ht.2.trans hl.le⟩, hx⟩, rfl⟩
    exact ((chFirstUpcrossing_isLeast j x hA hB f ⟨t.val, htset⟩).2 htset).trans ht.2

/-- The completed stopping interval always has positive width.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_lt_right {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B)
    (f : C(Set.Icc A B, ℝ)) : chFirstUpcrossing j x hA hB f < j + 2 := by
  -- The default and all hits are at most j + 1.
  have h := (chFirstUpcrossing_mem_Icc j x hA hB f).2
  linarith

/-- The value at the selected left endpoint identifies genuine hits.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_hit_iff {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Set.Icc A B, ℝ)) :
    x ≤ f ⟨chFirstUpcrossing j x hA hB f,
      hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
      (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩ ↔
      (chUpcrossingHitSet j x f).Nonempty := by
  -- A threshold value at the selected point is itself a hit.
  constructor
  · intro hx
    exact ⟨_, ⟨⟨chFirstUpcrossing j x hA hB f,
      hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
      (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩,
      ⟨chFirstUpcrossing_mem_Icc j x hA hB f, hx⟩, rfl⟩⟩
  · intro h
    -- Compactness makes the first point an actual member of the hit set.
    obtain ⟨t, ht, he⟩ := (chFirstUpcrossing_isLeast j x hA hB f h).1
    have : t = ⟨chFirstUpcrossing j x hA hB f,
      hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
      (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩ := Subtype.ext he
    simpa only [this] using ht.2

/-- A hit occurs exactly when the maximum on the search interval reaches the level.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chUpcrossingHitSet_nonempty_iff_max {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Set.Icc A B, ℝ)) :
    (chUpcrossingHitSet j x f).Nonempty ↔
      x ≤ sSup (f '' {t : Set.Icc A B | t.val ∈ Set.Icc j (j + 1)}) := by
  let K : Set (Set.Icc A B) := {t | t.val ∈ Set.Icc j (j + 1)}
  have hc : IsCompact K := isCompact_univ.of_isClosed_subset
    (isClosed_Icc.preimage continuous_subtypeVal) (subset_univ _)
  have hn : K.Nonempty := ⟨⟨j, hA, by linarith⟩, by simp [K]⟩
  -- The continuous path attains its maximum on the compact search interval.
  obtain ⟨t, ht, hmax, hbound⟩ := hc.exists_sSup_image_eq_and_ge hn f.continuous.continuousOn
  change (chUpcrossingHitSet j x f).Nonempty ↔ x ≤ sSup (f '' K)
  rw [hmax]
  constructor
  · rintro ⟨_, u, ⟨hu, hxu⟩, rfl⟩
    exact hxu.trans (hbound u hu)
  · intro hx
    exact ⟨t.val, t, ⟨ht, hx⟩, rfl⟩

/-- A path starting below the level equals it at its first hit.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_eq_level {A B : ℝ} (j x : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Set.Icc A B, ℝ))
    (hstart : f ⟨j, hA, by linarith⟩ < x)
    (hhit : (chUpcrossingHitSet j x f).Nonempty) :
    f ⟨chFirstUpcrossing j x hA hB f,
      hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
      (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩ = x := by
  let a : Set.Icc A B := ⟨j, hA, by linarith⟩
  let b : Set.Icc A B := ⟨chFirstUpcrossing j x hA hB f,
    hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
    (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩
  have hab : a ≤ b := (chFirstUpcrossing_mem_Icc j x hA hB f).1
  have hx : x ≤ f b := (chFirstUpcrossing_hit_iff j x hA hB f).2 hhit
  -- Intermediate values give a level point no later than the first hit.
  have hAB : A ≤ B := hA.trans (by linarith)
  let g : ℝ → ℝ := fun t => f (Set.projIcc A B hAB t)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have ha : g j = f a := by
    dsimp [g, a]
    rw [Set.projIcc_of_mem hAB (show j ∈ Set.Icc A B from ⟨hA, by linarith⟩)]
  have hb : g b.val = f b := by simp [g, Set.projIcc_of_mem]
  obtain ⟨u, hu, hux⟩ := intermediate_value_Icc hab hg.continuousOn (by
    rw [ha, hb]
    exact ⟨hstart.le, hx⟩)
  have huAB : u ∈ Set.Icc A B := ⟨hA.trans hu.1, hu.2.trans b.property.2⟩
  have huval : f ⟨u, huAB⟩ = x := by simpa [g, Set.projIcc_of_mem hAB huAB] using hux
  have huHit : u ∈ chUpcrossingHitSet j x f :=
    ⟨⟨u, huAB⟩, ⟨⟨hu.1, hu.2.trans (chFirstUpcrossing_mem_Icc j x hA hB f).2⟩,
      huval.ge⟩, rfl⟩
  -- Leastness forces that level point to be the selected endpoint.
  have hbu : b.val ≤ u := (chFirstUpcrossing_isLeast j x hA hB f hhit).2 huHit
  have : u = b.val := le_antisymm hu.2 hbu
  simpa only [this] using huval

/-- A threshold hit on an observed compact prefix is exterior measurable.
Source: Corwin–Hammond Definition 2.4 and Lemma 5.1. -/
theorem chUpcrossing_prefix_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B j x l r c : ℝ) (i : Fin (N + 1))
    (hA : A ≤ j) (hB : j + 1 ≤ B) (hj : j ≤ c)
    (hcl : c ≤ l) (hcB : c ≤ j + 1) :
    MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
      inferInstance] {X | ∃ t : Set.Icc A B, t.val ∈ Set.Icc j c ∧ x ≤ X i t} := by
  classical
  have hjl := hj
  let T := Set.Icc j c
  let S := ↥((Set.Iic l ∪ Set.Ici r) ∩ Set.Icc A B)
  let : Nonempty T := ⟨⟨j, le_rfl, hjl⟩⟩
  let embed : T → S := fun t => ⟨t.val, Or.inl (t.property.2.trans hcl),
    hA.trans t.property.1, t.property.2.trans (hcB.trans hB)⟩
  have hembed : Continuous embed := continuous_subtypeVal.subtype_mk _
  let embedFull : T → Set.Icc A B := fun t => ⟨t.val,
    hA.trans t.property.1, t.property.2.trans (hcB.trans hB)⟩
  have hembedFull : Continuous embedFull := continuous_subtypeVal.subtype_mk _
  let F : RescaledMelonSubwindowObservation I A B l r → C(T, ℝ) := fun o =>
    if hi : i ∈ I then (o.1 ⟨i, hi⟩).comp ⟨embed, hembed⟩
    else (o.2 ⟨i, hi⟩).comp ⟨embedFull, hembedFull⟩
  -- Restriction to the compact prefix uses only the actual exterior.
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    dsimp [F]
    split_ifs with hi
    · exact (ContinuousMap.measurable_eval (embed t)).comp
        ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∈ I})).comp measurable_fst)
    · exact (ContinuousMap.measurable_eval (embedFull t)).comp
        ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∉ I})).comp measurable_snd)
  let D : Set (RescaledMelonSubwindowObservation I A B l r) :=
    {o | x ≤ sSup (Set.range (F o))}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_const (continuous_compact_path_max.measurable.comp hF)
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨D, hD, ?_⟩
  ext X
  simp only [mem_preimage, mem_ofPred_eq]
  -- Compactness makes the prefix maximum an attained threshold witness.
  let f := F (rescaledMelonSubwindowObserve I A B l r X)
  have hf (t : T) : f t = X i (embedFull t) := by
    dsimp [f, F, rescaledMelonSubwindowObserve, embed, embedFull]
    split_ifs <;> rfl
  obtain ⟨t, _, ht, hmax⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
    Set.univ_nonempty f.continuous.continuousOn
  simp only [Set.image_univ] at ht
  change x ≤ sSup (Set.range f) ↔ _
  rw [ht]
  constructor
  · intro hx
    exact ⟨embedFull t, t.property, by simpa [hf t] using hx⟩
  · rintro ⟨u, hu, hxu⟩
    let v : T := ⟨u.val, hu⟩
    have hv : f v = X i u := by simpa [v, embedFull] using hf v
    exact hxu.trans (hv ▸ hmax v (Set.mem_univ v))

/-- The first-hit interval satisfies the endpoint tests of
`rescaledMelon_stopping_strict_measurable`.
Source: Corwin–Hammond Definition 2.4 and Lemma 5.1. -/
theorem chFirstUpcrossing_stopping_domain {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B j x : ℝ) (i : Fin (N + 1))
    (hA : A ≤ j) (hB : j + 1 ≤ B) :
    ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2} := by
  classical
  intro l r _ _ _
  -- The right test and the two outer left-test cases are constant.
  by_cases hr : r ≤ j + 2
  · by_cases hl : l < j
    · have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
          chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2} = ∅ := by
        ext X
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h _
        exact (not_le_of_gt hl) ((chFirstUpcrossing_mem_Icc j x hA hB (X i)).1.trans h)
      rw [he]
      exact @MeasurableSet.empty _ (MeasurableSpace.comap
        (rescaledMelonSubwindowObserve I A B l r) inferInstance)
    · by_cases hc : j + 1 ≤ l
      · have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
            chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2} = Set.univ := by
          ext X
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          exact ⟨(chFirstUpcrossing_mem_Icc j x hA hB (X i)).2.trans hc, hr⟩
        rw [he]
        exact MeasurableSet.univ
      · have hjl : j ≤ l := le_of_not_gt hl
        have hlcap : l < j + 1 := lt_of_not_ge hc
        have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
            chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2} =
          {X | ∃ t : Set.Icc A B, t.val ∈ Set.Icc j l ∧ x ≤ X i t} := by
          ext X
          simp only [mem_ofPred_eq, hr, and_true]
          exact chFirstUpcrossing_le_iff j x l hA hB (X i) hlcap
        rw [he]
        exact chUpcrossing_prefix_measurable I A B j x l r l i hA hB hjl le_rfl hlcap.le
  · have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
        chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2} = ∅ := by
      ext X
      simp [hr]
    rw [he]
    exact @MeasurableSet.empty _ (MeasurableSpace.comap
      (rescaledMelonSubwindowObserve I A B l r) inferInstance)

/-- On a legal right endpoint test, a genuine first hit is exactly a hit in the
observed closed prefix, including when that prefix is empty.
Source: Corwin–Hammond Definition 2.4 and Lemma 5.1. -/
theorem chFirstUpcrossing_hit_test_iff {A B : ℝ} (j x l r : ℝ)
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Set.Icc A B, ℝ))
    (hr : r ≤ j + 2) :
    (chFirstUpcrossing j x hA hB f ≤ l ∧ r ≤ j + 2 ∧
      x ≤ f ⟨chFirstUpcrossing j x hA hB f,
        hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
        (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩) ↔
      ∃ t : Set.Icc A B, t.val ∈ Set.Icc j (min l (j + 1)) ∧ x ≤ f t := by
  -- The checked value at the endpoint is equivalent to a genuine hit.
  rw [chFirstUpcrossing_hit_iff j x hA hB f]
  constructor
  · rintro ⟨hle, _, hhit⟩
    obtain ⟨t, ht, he⟩ := (chFirstUpcrossing_isLeast j x hA hB f hhit).1
    exact ⟨t, ⟨ht.1.1, le_min (by simpa only [he] using hle) ht.1.2⟩, ht.2⟩
  · rintro ⟨t, ht, hx⟩
    have hh : t.val ∈ chUpcrossingHitSet j x f :=
      ⟨t, ⟨⟨ht.1, ht.2.trans (min_le_right _ _)⟩, hx⟩, rfl⟩
    exact ⟨((chFirstUpcrossing_isLeast j x hA hB f ⟨t.val, hh⟩).2 hh).trans
      (ht.2.trans (min_le_left _ _)), hr, ⟨t.val, hh⟩⟩

/-- The legal endpoint test restricted to genuine hits is exterior measurable.
Source: Corwin–Hammond Definition 2.4 and Lemma 5.1. -/
theorem chFirstUpcrossing_hit_test_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B j x l r : ℝ) (i : Fin (N + 1))
    (hA : A ≤ j) (hB : j + 1 ≤ B) :
    MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
      inferInstance] {X | chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2 ∧
        x ≤ X i ⟨chFirstUpcrossing j x hA hB (X i),
          hA.trans (chFirstUpcrossing_mem_Icc j x hA hB (X i)).1,
          (chFirstUpcrossing_mem_Icc j x hA hB (X i)).2.trans hB⟩} := by
  -- Outside the legal right test the event is empty.
  by_cases hr : r ≤ j + 2
  · by_cases hj : j ≤ l
    · have heq : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
          chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2 ∧
          x ≤ X i ⟨chFirstUpcrossing j x hA hB (X i),
            hA.trans (chFirstUpcrossing_mem_Icc j x hA hB (X i)).1,
            (chFirstUpcrossing_mem_Icc j x hA hB (X i)).2.trans hB⟩} =
        {X | ∃ t : Set.Icc A B, t.val ∈ Set.Icc j (min l (j + 1)) ∧ x ≤ X i t} := by
        ext X
        exact chFirstUpcrossing_hit_test_iff j x l r hA hB (X i) hr
      rw [heq]
      -- The observed prefix has a measurable attained maximum.
      exact chUpcrossing_prefix_measurable I A B j x l r (min l (j + 1)) i hA hB
        (le_min hj (by linarith)) (min_le_left _ _) (min_le_right _ _)
    · have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
          chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2 ∧
          x ≤ X i ⟨chFirstUpcrossing j x hA hB (X i),
            hA.trans (chFirstUpcrossing_mem_Icc j x hA hB (X i)).1,
            (chFirstUpcrossing_mem_Icc j x hA hB (X i)).2.trans hB⟩} = ∅ := by
        ext X
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h _ _
        exact (not_le_of_gt (lt_of_not_ge hj))
          ((chFirstUpcrossing_mem_Icc j x hA hB (X i)).1.trans h)
      rw [he]
      exact @MeasurableSet.empty _ (MeasurableSpace.comap
        (rescaledMelonSubwindowObserve I A B l r) inferInstance)
  · have he : {X : Fin (N + 1) → C(Set.Icc A B, ℝ) |
        chFirstUpcrossing j x hA hB (X i) ≤ l ∧ r ≤ j + 2 ∧
        x ≤ X i ⟨chFirstUpcrossing j x hA hB (X i),
          hA.trans (chFirstUpcrossing_mem_Icc j x hA hB (X i)).1,
          (chFirstUpcrossing_mem_Icc j x hA hB (X i)).2.trans hB⟩} = ∅ := by
      ext X
      simp [hr]
    rw [he]
    exact @MeasurableSet.empty _ (MeasurableSpace.comap
      (rescaledMelonSubwindowObserve I A B l r) inferInstance)

/-- The completed top-row interval lies strictly inside the ambient interval.
Source: Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_strict_guard {N : ℕ} (A B j x : ℝ)
    (i : Fin (N + 1)) (hA : A < j) (hB : j + 2 < B) :
    ∀ X : Fin (N + 1) → C(Set.Icc A B, ℝ),
      A < chFirstUpcrossing j x hA.le (by linarith) (X i) ∧ j + 2 < B := by
  intro X
  -- The endpoint belongs to the search interval, which is strictly inside the ambient interval.
  exact ⟨hA.trans_le (chFirstUpcrossing_mem_Icc j x hA.le (by linarith) (X i)).1, hB⟩

/-- The completed top-row stopping interval supplies the strict exterior tests.
Source: `rescaledMelon_stopping_strict_measurable` and Corwin–Hammond Lemma 5.1. -/
theorem chFirstUpcrossing_stopping_strict_measurable {N : ℕ}
    (I : Finset (Fin (N + 1))) (A B j x L R : ℝ) (hLR : L < R)
    (i : Fin (N + 1)) (hA : A < j) (hB : j + 2 < B)
    (p q : ℝ) (hp : p ≤ L) (hq : R ≤ q) :
    MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B L R)
      inferInstance] {X | chFirstUpcrossing j x hA.le (by linarith) (X i) < p ∧
        q < j + 2} := by
  -- Apply the strict-test theorem to the verified endpoint guard and stopping test.
  exact rescaledMelon_stopping_strict_measurable I A B L R hLR
    (fun X => chFirstUpcrossing j x hA.le (by linarith) (X i)) (fun _ => j + 2)
    (chFirstUpcrossing_strict_guard A B j x i hA hB)
    (chFirstUpcrossing_stopping_domain I A B j x i hA.le (by linarith)) p q hp hq

end PathLaws.DL
