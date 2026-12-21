/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonUniformRankLowerTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs

/-! Uniform compact height bounds for the normalized melon. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

-- Each fixed-size continuous ensemble has a finite compact height cutoff.
private theorem fixed_size_cutoff (n : ℕ) (U V ε : ℝ) (hε : 0 < ε)
    (μ : Measure (Fin n → C(Icc U V, ℝ))) [IsProbabilityMeasure μ] :
    ∃ M : ℝ, 0 < M ∧
      1 - ε ≤ μ.real {X | ∀ i t, -M ≤ X i t ∧ X i t ≤ M} := by
  classical
  -- The norm exceedance events decrease to the empty set.
  let S : ℕ → Set (Fin n → C(Icc U V, ℝ)) := fun j => {X | (j : ℝ) < ‖X‖}
  have hS : ∀ j, NullMeasurableSet (S j) μ := fun j =>
    (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet
  have hsempty : ⋂ j, S j = ∅ := by
    ext X
    simp only [mem_iInter, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨j, hj⟩ := exists_nat_gt ‖X‖
    linarith [h j]
  obtain ⟨j, hj⟩ := exists_measure_iInter_lt hS (ENNReal.ofReal_pos.mpr hε)
    ⟨0, measure_ne_top μ _⟩ hsempty
  have hj' : μ (S j) < ENNReal.ofReal ε :=
    (measure_mono (show S j ⊆ ⋂ n ≤ j, S n from by
      intro X hX
      simp only [mem_iInter]
      intro q hq
      change (q : ℝ) < ‖X‖
      exact (Nat.cast_le.mpr hq).trans_lt hX)).trans_lt hj
  let M : ℝ := (j : ℝ) + 1
  have hgood : MeasurableSet (S j)ᶜ := (measurableSet_lt measurable_const
    continuous_norm.measurable).compl
  have hb : μ.real (S j) < ε := by
    have := ENNReal.toReal_lt_toReal (measure_ne_top μ (S j)) ENNReal.ofReal_ne_top |>.2 hj'
    simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using this
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  -- The ensemble norm dominates every row evaluation.
  have hsub : (S j)ᶜ ⊆ {X | ∀ i t, -M ≤ X i t ∧ X i t ≤ M} := by
    intro X hX i t
    have hn : ‖X‖ ≤ j := not_lt.mp hX
    have hi : ‖X i‖ ≤ ‖X‖ := norm_le_pi_norm X i
    have ht := (X i).norm_coe_le_norm t
    have ht_abs : |X i t| ≤ ‖X i‖ := by simpa only [Real.norm_eq_abs] using ht
    have ha : |X i t| ≤ M := by dsimp [M]; linarith
    exact abs_le.mp ha
  have htotal := measureReal_add_measureReal_compl (μ := μ) hgood
  have hmono := measureReal_mono (μ := μ) hsub
  have huniv : μ.real univ = 1 := by simp [Measure.real]
  rw [huniv] at htotal
  simp only [compl_compl] at htotal
  linarith

-- Pull the top-row compact event through the common unrestricted path law.
private theorem top_upper_tail {U V A : ℝ} (hL : U ≤ -A) (hA : 0 < A)
    (hR : A ≤ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ m : ℕ in atTop,
      let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      P.real {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ M < X 0 t} < ε := by
  classical
  obtain ⟨L, hL', M, ht⟩ := rescaledMelon_normalized_compact_max_tail A hA ε hε
  refine ⟨M, ?_⟩
  filter_upwards [ht] with m hm
  let a : ℝ := -(L : ℝ) - 1
  let b : ℝ := (L : ℝ) + 3
  let μ : Measure (Fin (m + 2) → C(ℝ, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure
  let E : Set (Fin (m + 2) → C(Icc U V, ℝ)) :=
    {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ M < X 0 t}
  let F : Set (Fin (m + 2) → C(Icc a b, ℝ)) :=
    {X | ∃ t : Icc a b, t.val ∈ Icc (-A) A ∧ M < X 0 t}
  have hE : MeasurableSet E := by
    apply IsOpen.measurableSet
    simp only [E, Set.ofPred_exists]
    refine isOpen_iUnion fun t => ?_
    by_cases ht : t.val ∈ Icc (-A) A
    · simpa only [ht, true_and, Function.comp_apply] using
        (isOpen_lt continuous_const
          ((continuous_eval_const t).comp (continuous_apply (0 : Fin (m + 2)))))
    · simp [ht]
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    simp only [F, Set.ofPred_exists]
    refine isOpen_iUnion fun t => ?_
    by_cases ht : t.val ∈ Icc (-A) A
    · simpa only [ht, true_and, Function.comp_apply] using
        (isOpen_lt continuous_const
          ((continuous_eval_const t).comp (continuous_apply (0 : Fin (m + 2)))))
    · simp [ht]
  -- Both restrictions evaluate the same raw row at the same real time.
  have hpre : (rescaledMelonNormalizedWindow U V) ⁻¹' E =
      (rescaledMelonNormalizedWindow a b) ⁻¹' F := by
    ext X
    constructor
    · rintro ⟨t, ht, hx⟩
      refine ⟨⟨t.val, ?_, ?_⟩, ht, hx⟩ <;> dsimp [a, b] <;> linarith [ht.1, ht.2]
    · rintro ⟨t, ht, hx⟩
      refine ⟨⟨t.val, ?_, ?_⟩, ht, hx⟩ <;> linarith [ht.1, ht.2]
  let : IsProbabilityMeasure μ := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let : IsProbabilityMeasure (μ.map (rescaledMelonNormalizedWindow a b)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rescaledMelonNormalizedWindow a
      b).aemeasurable).2 inferInstance
  -- A crossing of the threshold lies below the compact supremum event.
  have hcmp : (μ.map (rescaledMelonNormalizedWindow a b)).real F ≤
      (μ.map (rescaledMelonNormalizedWindow a b)).real
        {X | M < sSup (X 0 '' {t : Icc a b | t.val ∈ Icc (-A) A})} := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro X hX
    obtain ⟨t, ht, hx⟩ := hX
    exact hx.trans_le (le_csSup (((isCompact_range (X 0).continuous).bddAbove).mono
      (by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩)) ⟨t, ht, rfl⟩)
  change (μ.map (rescaledMelonNormalizedWindow U V)).real E < ε
  rw [measureReal_def, Measure.map_apply (measurable_rescaledMelonNormalizedWindow U V) hE,
    hpre, ← Measure.map_apply (measurable_rescaledMelonNormalizedWindow a b) hF,
    ← measureReal_def]
  exact hcmp.trans_lt hm

-- Combine the two tails on a common positive-clock window.
private theorem eventual_height (k : ℕ) (hk : 0 < k) {U V A : ℝ}
    (hL : U ≤ -A) (hA : 0 < A) (hR : A ≤ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in atTop,
      ∀ R : ℝ, M ≤ R →
      let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      1 - ε ≤ P.real {X | ∀ i : Fin (m + 2), i.val < k →
        ∀ t : Icc U V, t.val ∈ Icc (-A) A → -R ≤ X i t ∧ X i t ≤ R} := by
  classical
  obtain ⟨B, hB, hbottom⟩ := rescaledMelon_normalized_uniform_rank_lower_tail
    (k - 1) hL hA hR (ε / 2) (by positivity)
  obtain ⟨C, htop⟩ := top_upper_tail hL hA hR (ε / 2) (by positivity)
  refine ⟨max B C, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  filter_upwards [hbottom, htop,
    (tendsto_add_atTop_nat 1).eventually (rescaledMelonTime_eventually_pos_at U)] with m hb ht hc
  intro R hR'
  obtain ⟨hi, hb⟩ := hb
  let j : Fin (m + 2) := ⟨k - 1, hi⟩
  let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow U V)
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let D : Set (Fin (m + 2) → C(Icc U V, ℝ)) :=
    {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X j t < -B}
  let E : Set (Fin (m + 2) → C(Icc U V, ℝ)) :=
    {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ C < X 0 t}
  let G : Set (Fin (m + 2) → C(Icc U V, ℝ)) :=
    {X | ∀ i : Fin (m + 2), i.val < k → ∀ t : Icc U V,
      t.val ∈ Icc (-A) A → -R ≤ X i t ∧ X i t ≤ R}
  have hG : MeasurableSet G := by
    apply IsClosed.measurableSet
    simp only [G, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => ?_
    change IsClosed {X : Fin (m + 2) → C(Icc U V, ℝ) | -R ≤ X i t ∧ X i t ≤ R}
    have hcont : Continuous (fun X : Fin (m + 2) → C(Icc U V, ℝ) => X i t) :=
      (continuous_eval_const t).comp (continuous_apply i)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hord := rescaledMelonNormalizedWindow_ordered (B := V) ⟨m + 2, by omega⟩ hc
  -- On the ordered event, the last selected row and top row trap every row.
  have hcover : Gᶜ ≤ᵐ[P] D ∪ E := by
    filter_upwards [hord] with X hX
    intro hbad
    by_contra hde
    have hd : X ∉ D := fun h => hde (Or.inl h)
    have he : X ∉ E := fun h => hde (Or.inr h)
    apply hbad
    intro i hik t ht'
    have hji : i ≤ j := by apply Fin.le_def.mpr; dsimp [j]; omega
    have hzero : (0 : Fin (m + 2)) ≤ i := Fin.zero_le i
    have hlow : X j t ≤ X i t := by
      have h := (hX t).monotone (Fin.rev_le_rev.mpr hji)
      change X j.rev.rev t ≤ X i.rev.rev t at h
      rw [Fin.rev_rev, Fin.rev_rev] at h
      exact h
    have hupp : X i t ≤ X 0 t := by
      have h := (hX t).monotone (Fin.rev_le_rev.mpr hzero)
      change X i.rev.rev t ≤ X (0 : Fin (m + 2)).rev.rev t at h
      rw [Fin.rev_rev, Fin.rev_rev] at h
      exact h
    have hdb : -B ≤ X j t := le_of_not_gt (fun h => hd ⟨t, ht', h⟩)
    have hec : X 0 t ≤ C := le_of_not_gt (fun h => he ⟨t, ht', h⟩)
    constructor
    · linarith [le_max_left B C]
    · linarith [le_max_right B C]
  -- Charge the two tails exactly once each.
  have hbad : P.real Gᶜ ≤ P.real D + P.real E := by
    have hmeas : P Gᶜ ≤ P (D ∪ E) := measure_mono_ae hcover
    have hreal := ENNReal.toReal_mono (measure_ne_top P _) hmeas
    exact hreal.trans (measureReal_union_le D E)
  have hsum := measureReal_add_measureReal_compl (μ := P) hG
  have huniv : P.real univ = 1 := by simp [Measure.real]
  rw [huniv] at hsum
  change P.real D ≤ ε / 2 at hb
  change P.real E < ε / 2 at ht
  change 1 - ε ≤ P.real G
  linarith

/-- Uniform normalized height control on the outer window in
Corwin–Hammond Proposition 3.5(7), using
`rescaledMelon_normalized_compact_max_tail` and
`rescaledMelon_normalized_uniform_rank_lower_tail`. -/
theorem rescaledMelon_normalized_uniform_height
    (k : ℕ) (hk : 0 < k) {T U V : ℝ} (hT : 0 < T)
    (hL : U ≤ -(T + 2)) (hR : T + 2 ≤ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ), k ≤ m + 2 →
      let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      1 - ε ≤ P.real {X | ∀ i : Fin (m + 2), i.val < k →
        ∀ t : Icc U V, t.val ∈ Icc (-(T + 2)) (T + 2) →
          -M ≤ X i t ∧ X i t ≤ M} := by
  classical
  -- The tail bounds and clock guard hold from one deterministic size onward.
  obtain ⟨B, hB, hlarge⟩ := eventual_height k hk hL (by linarith : 0 < T + 2) hR ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlarge
  -- For the finite prefix, take the maximum of the individual path cutoffs.
  have hprefix : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m < N,
      let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      1 - ε ≤ P.real {X | ∀ i t, -C ≤ X i t ∧ X i t ≤ C} := by
    intro N
    induction N with
    | zero => exact ⟨1, by norm_num, by simp⟩
    | succ N ih =>
      obtain ⟨C, hC, hprev⟩ := ih
      let P : Measure (Fin (N + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨N + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
        (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
          (rescaledBrownianMelonLaw ⟨N + 2, by omega⟩).prop
      obtain ⟨D, _, hD⟩ := fixed_size_cutoff (N + 2) U V ε hε P
      refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
      intro m hm
      let Q : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow U V)
      let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
      by_cases heq : m = N
      · subst m
        change 1 - ε ≤ P.real {X | ∀ i t, -(max C D) ≤ X i t ∧ X i t ≤ max C D}
        apply hD.trans (measureReal_mono (μ := P) ?_)
        intro X hX i t
        obtain ⟨hl, hr⟩ := hX i t
        exact ⟨(neg_le_neg (le_max_right C D)).trans hl, hr.trans (le_max_right C D)⟩
      · have hm' : m < N := by omega
        have hp := hprev m hm'
        change 1 - ε ≤ Q.real {X | ∀ i t, -(max C D) ≤ X i t ∧ X i t ≤ max C D}
        apply hp.trans (measureReal_mono (μ := Q) ?_)
        intro X hX i t
        obtain ⟨hl, hr⟩ := hX i t
        exact ⟨(neg_le_neg (le_max_left C D)).trans hl, hr.trans (le_max_left C D)⟩
  obtain ⟨C, _, hC⟩ := hprefix N
  refine ⟨max B C, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro m _
  by_cases hm : N ≤ m
  · exact hN m hm (max B C) (le_max_left _ _)
  · let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
    have hp := hC m (by omega)
    change 1 - ε ≤ P.real {X | ∀ i : Fin (m + 2), i.val < k →
      ∀ t : Icc U V, t.val ∈ Icc (-(T + 2)) (T + 2) →
        -(max B C) ≤ X i t ∧ X i t ≤ max B C}
    apply hp.trans (measureReal_mono (μ := P) ?_)
    intro X hX i _ t _
    obtain ⟨hl, hr⟩ := hX i t
    exact ⟨(neg_le_neg (le_max_right B C)).trans hl, hr.trans (le_max_right B C)⟩

end PathLaws.DL
