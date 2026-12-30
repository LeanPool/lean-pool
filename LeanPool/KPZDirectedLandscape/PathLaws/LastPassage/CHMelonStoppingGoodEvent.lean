/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonUniformMaxHeight
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryUpperRankTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedGap

/-! Fixed-time bounds for the stopping event of Corwin–Hammond (29), (33). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- The fixed-time H2 bounds on the normalized window follow from the actual
melon upper and lower tails. Source: Corwin–Hammond Proposition 3.12, H2;
`rescaledBrownianMelonLaw_top_upper_tail` and
`rescaledBrownianMelonLaw_rank_lower_tail`. -/
theorem rescaledMelon_normalized_fixed_time_tails (L R : ℝ) (t : Icc L R)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
      let P : Measure (Fin (m + 2) → C(Icc L R, ℝ)) := (rescaledBrownianMelonLaw ⟨m + 2,
        by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow L R)
      P.real {X | K < X 0 t} < δ ∧ P.real {X | X 0 t < -K} < δ := by
  -- Choose one threshold for both actual fixed-time tails.
  obtain ⟨U, hU⟩ := rescaledBrownianMelonLaw_top_upper_tail t.val δ hδ
  obtain ⟨D, hD, htail⟩ := rescaledBrownianMelonLaw_rank_lower_tail t.val 0 δ hδ
  refine ⟨max (U : ℝ) D / Real.sqrt 2, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hU,
    (tendsto_add_atTop_nat 1).eventually htail] with m hu hd
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hr, hd⟩ := hd
  let μ : Measure (Fin (m + 2) → C(ℝ, ℝ)) := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure
  let : IsProbabilityMeasure μ := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let F := rescaledMelonNormalizedWindow (n := m + 2) L R
  have hs : 0 < Real.sqrt 2 := by positivity
  -- Pull back each normalized evaluation and compare using √2 > 0.
  have hmapU : (μ.map F).real {X | max (U : ℝ) D / Real.sqrt 2 < X 0 t} ≤
      μ.real {X | (U : ℝ) < X 0 t.val} := by
    have hm : MeasurableSet {X : Fin (m + 2) → C(Icc L R, ℝ) | max (U : ℝ) D / Real.sqrt 2 < X 0 t}
      :=
      measurableSet_lt measurable_const ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply
        0))
    rw [measureReal_def, Measure.map_apply (measurable_rescaledMelonNormalizedWindow L R) hm]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro X hX
    change max (U : ℝ) D / Real.sqrt 2 < X 0 t.val / Real.sqrt 2 at hX
    exact lt_of_le_of_lt (le_max_left _ _) ((div_lt_div_iff_of_pos_right hs).mp hX)
  have hmapD : (μ.map F).real {X | X 0 t < -(max (U : ℝ) D / Real.sqrt 2)} ≤
      μ.real {X | X ⟨0, hr⟩ t.val ≤ -D} := by
    have hm : MeasurableSet {X : Fin (m + 2) → C(Icc L R, ℝ) | X 0 t < -(max (U : ℝ) D / Real.sqrt
      2)} :=
      measurableSet_lt ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0))
        measurable_const
    rw [measureReal_def, Measure.map_apply (measurable_rescaledMelonNormalizedWindow L R) hm]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro X hX
    change X 0 t.val / Real.sqrt 2 < -(max (U : ℝ) D / Real.sqrt 2) at hX
    have : X 0 t.val < -max (U : ℝ) D := by
      rw [← neg_div] at hX
      exact (div_lt_div_iff_of_pos_right hs).mp hX
    exact (this.trans_le (neg_le_neg (le_max_right _ _))).le
  exact ⟨hmapU.trans_lt hu, hmapD.trans_lt hd⟩

/-- The normalized top row has a uniform compact-window upper bound.
Source: Corwin–Hammond Lemma 5.1, (24), with the fixed-time H2 bounds
`rescaledMelon_normalized_fixed_time_tails`. -/
theorem rescaledMelon_normalized_compact_max_tail (A : ℝ) (hA : 0 < A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, A ≤ L ∧ ∃ M : ℝ, ∀ᶠ m : ℕ in atTop,
      let P : Measure (Fin (m + 2) → C(Icc (-(L : ℝ) - 1) ((L : ℝ) + 3), ℝ)) :=
        (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
          (rescaledMelonNormalizedWindow (-(L : ℝ) - 1) ((L : ℝ) + 3))
      P.real {X | M < sSup (X 0 '' {t : Icc (-(L : ℝ) - 1) ((L : ℝ) + 3) | t.val ∈ Icc (-A) A})} < ε
        := by
  -- Enlarge the physical window to the integer window required by Lemma 5.1.
  obtain ⟨L, hL⟩ := exists_nat_ge A
  refine ⟨L, hL, ?_⟩
  exact rescaledMelon_uniform_max_height A hA L hL
    (fun t δ hδ => rescaledMelon_normalized_fixed_time_tails _ _ t δ hδ) ε hε

/-- A fixed-rank endpoint of the normalized window has a uniform lower tail.
Source: `rescaledBrownianMelonLaw_rank_lower_tail`, Corwin–Hammond
Proposition 3.12, H2. -/
theorem rescaledMelon_normalized_rank_lower_tail (L R : ℝ) (t : Icc L R)
    (rank : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop,
      ∃ hr : rank < m + 2,
        let P : Measure (Fin (m + 2) → C(Icc L R, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow L R)
        P.real {X | X ⟨rank, hr⟩ t < -K} < δ := by
  -- Pull the actual fixed-rank tail through the normalized window map.
  obtain ⟨D, hD, htail⟩ := rescaledBrownianMelonLaw_rank_lower_tail t.val rank δ hδ
  refine ⟨D / Real.sqrt 2, div_nonneg hD (Real.sqrt_nonneg _), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually htail] with m hd
  obtain ⟨_, hr, hd⟩ := hd
  refine ⟨hr, ?_⟩
  let μ : Measure (Fin (m + 2) → C(ℝ, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure
  let : IsProbabilityMeasure μ := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  have hs : 0 < Real.sqrt 2 := by positivity
  have hm : MeasurableSet {X : Fin (m + 2) → C(Icc L R, ℝ) |
      X ⟨rank, hr⟩ t < -(D / Real.sqrt 2)} :=
    measurableSet_lt ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply _))
      measurable_const
  have hb : (μ.map (rescaledMelonNormalizedWindow L R)).real
      {X | X ⟨rank, hr⟩ t < -(D / Real.sqrt 2)} ≤
      μ.real {X | X ⟨rank, hr⟩ t.val ≤ -D} := by
    rw [measureReal_def, Measure.map_apply (measurable_rescaledMelonNormalizedWindow L R) hm]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro X hX
    change X ⟨rank, hr⟩ t.val / Real.sqrt 2 < -(D / Real.sqrt 2) at hX
    rw [← neg_div] at hX
    exact ((div_lt_div_iff_of_pos_right hs).mp hX).le
  exact hb.trans_lt hd

/-- The stopping event of Corwin–Hammond (29), (33) has uniformly high
probability for the actual rescaled melon, restricted to the normalized
window. Row index `k` is the paper's row `k + 1` (indices start at zero).
The top-row maximum and endpoint tails are supplied by
`rescaledMelon_normalized_compact_max_tail` and
`rescaledMelon_normalized_rank_lower_tail`. -/
theorem rescaledMelon_stopping_good_event (k : ℕ) (_hk : 1 ≤ k)
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ hL : A ≤ L, ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ hr : k < m + 2, ∀ M : ℝ, C ≤ M →
        let P : Measure (Fin (m + 2) → C(Icc (-(L : ℝ) - 1) ((L : ℝ) + 3), ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow (-(L : ℝ) - 1) ((L : ℝ) + 3))
        let tl : Icc (-(L : ℝ) - 1) ((L : ℝ) + 3) := ⟨-A, by linarith, by linarith⟩
        let tr : Icc (-(L : ℝ) - 1) ((L : ℝ) + 3) := ⟨A, by linarith, by linarith⟩
        1 - ε ≤ P.real {X | sSup (X 0 '' {t | t.val ∈ Icc (-A) A}) ≤ M ∧
          -M ≤ X ⟨k, hr⟩ tl ∧ -M ≤ X ⟨k, hr⟩ tr} := by
  classical
  obtain ⟨L, hL, R, htop⟩ := rescaledMelon_normalized_compact_max_tail A hA (ε / 4) (by positivity)
  let a : ℝ := -(L : ℝ) - 1
  let b : ℝ := (L : ℝ) + 3
  let tl : Icc a b := ⟨-A, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let tr : Icc a b := ⟨A, by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨D, _, hleft⟩ := rescaledMelon_normalized_rank_lower_tail a b tl k (ε / 4) (by positivity)
  obtain ⟨E, _, hright⟩ := rescaledMelon_normalized_rank_lower_tail a b tr k (ε / 4) (by positivity)
  refine ⟨L, hL, max R (max D E), ?_⟩
  -- The three tail estimates hold together for all sufficiently large sizes.
  filter_upwards [htop, hleft, hright] with m ht hl hr
  obtain ⟨hi, hl⟩ := hl
  obtain ⟨_, hr⟩ := hr
  refine ⟨hi, ?_⟩
  intro M hM
  let P : Measure (Fin (m + 2) → C(Icc a b, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map (rescaledMelonNormalizedWindow a b)
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow a b).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let K : Set (Icc a b) := {t | t.val ∈ Icc (-A) A}
  let T : Set (Fin (m + 2) → C(Icc a b, ℝ)) := {X | sSup (X 0 '' K) ≤ M}
  let B : Set (Fin (m + 2) → C(Icc a b, ℝ)) := {X | X ⟨k, hi⟩ tl < -M}
  let D' : Set (Fin (m + 2) → C(Icc a b, ℝ)) := {X | X ⟨k, hi⟩ tr < -M}
  -- The compact-window maximum event is closed: it is an intersection of
  -- closed evaluation inequalities, and the image is bounded above.
  have hne : K.Nonempty := ⟨⟨0, by dsimp [a, b]; constructor <;> linarith⟩, by
    dsimp [K]
    constructor <;> linarith⟩
  have hT : MeasurableSet T := by
    have heq : T = ⋂ t : K, {X | X 0 t.val ≤ M} := by
      ext X
      simp only [T, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h t
        apply (le_csSup (s := X 0 '' K) ?_ ⟨t.val, t.property, rfl⟩).trans h
        exact ((isCompact_range (X 0).continuous).bddAbove).mono (by rintro _ ⟨s, _, rfl⟩; exact ⟨s,
          rfl⟩)
      · intro h
        apply csSup_le (hne.image (X 0))
        rintro _ ⟨t, ht, rfl⟩
        exact h ⟨t, ht⟩
    rw [heq]
    apply IsClosed.measurableSet
    refine isClosed_iInter fun t => ?_
    exact isClosed_le ((continuous_eval_const t.val).comp (continuous_apply 0)) continuous_const
  have hB : MeasurableSet B := measurableSet_lt
    ((ContinuousMap.measurable_eval tl).comp (measurable_pi_apply _)) measurable_const
  have hD : MeasurableSet D' := measurableSet_lt
    ((ContinuousMap.measurable_eval tr).comp (measurable_pi_apply _)) measurable_const
  have htop' : P.real Tᶜ < ε / 4 := by
    have hsub : Tᶜ ⊆ {X | R < sSup (X 0 '' K)} := by
      intro X hX
      have hx : ¬ sSup (X 0 '' K) ≤ M := hX
      have := not_le.mp hx
      exact lt_of_le_of_lt (le_trans (le_max_left _ _) hM) this
    exact (measureReal_mono hsub).trans_lt ht
  have hleft' : P.real B < ε / 4 := by
    apply (measureReal_mono (μ := P) (show B ⊆ {X | X ⟨k, hi⟩ tl < -D} from ?_)).trans_lt hl
    intro X hX
    exact hX.trans_le (neg_le_neg (le_trans (le_trans (le_max_left _ _) (le_max_right R _)) hM))
  have hright' : P.real D' < ε / 4 := by
    apply (measureReal_mono (μ := P) (show D' ⊆ {X | X ⟨k, hi⟩ tr < -E} from ?_)).trans_lt hr
    intro X hX
    exact hX.trans_le (neg_le_neg (le_trans (le_trans (le_max_right _ _) (le_max_right R _)) hM))
  -- The complement is covered by the three tail events.
  have hgood : MeasurableSet (T ∩ Bᶜ ∩ D'ᶜ) := (hT.inter hB.compl).inter hD.compl
  have hcover : (T ∩ Bᶜ ∩ D'ᶜ)ᶜ ⊆ Tᶜ ∪ B ∪ D' := by
    intro X hX
    simp only [mem_compl_iff, mem_inter_iff, not_and_or, not_not, mem_union] at hX ⊢
    tauto
  have hbad : P.real (T ∩ Bᶜ ∩ D'ᶜ)ᶜ < ε := by
    have hu := measureReal_union_le (μ := P) (Tᶜ ∪ B) D'
    have hv := measureReal_union_le (μ := P) Tᶜ B
    have hm := measureReal_mono (μ := P) hcover
    linarith
  have hall := measureReal_add_measureReal_compl (μ := P) hgood
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv] at hall
  have hfinal : 1 - ε ≤ P.real (T ∩ Bᶜ ∩ D'ᶜ) := by linarith
  change 1 - ε ≤ P.real {X | sSup (X 0 '' K) ≤ M ∧
    -M ≤ X ⟨k, hi⟩ tl ∧ -M ≤ X ⟨k, hi⟩ tr}
  have heq : {X : Fin (m + 2) → C(Icc a b, ℝ) | sSup (X 0 '' K) ≤ M ∧
      -M ≤ X ⟨k, hi⟩ tl ∧ -M ≤ X ⟨k, hi⟩ tr} = T ∩ Bᶜ ∩ D'ᶜ := by
    ext X
    simp [T, B, D', not_lt, and_assoc]
  rw [heq]
  exact hfinal

end PathLaws.DL
