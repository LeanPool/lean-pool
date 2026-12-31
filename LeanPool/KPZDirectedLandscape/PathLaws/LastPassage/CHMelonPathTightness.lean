/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.Provider.Tightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedPathLimit

/-! # CH melon path tightness -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL

private theorem padded_point_limit
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (i : ℕ) (t : ℝ) :
    ∃ P : ProbabilityMeasure ℝ,
      Tendsto (fun n => (Q n).map (fun f => f i t)) atTop (𝓝 P) := by
  -- A singleton grid reads the chosen row and time after the fixed size shift.
  let y : Fin 1 → ℝ := fun _ => t
  let rank : Fin 1 → Fin 1 → ℕ := fun _ _ => i
  have hN : ∀ a b, rank a b < i+1 := by intro a b; simp [rank]
  have hy : StrictMono y := by intro a b h; exact False.elim ((lt_irrefl a) (Subsingleton.elim b a ▸
    h))
  obtain ⟨P, hP, _⟩ := ordered_grid_weak_limit y hy rank hN
  let a : Fin (1*1) := ⟨0, by decide⟩
  let e : (Fin (1*1) → ℝ) → ℝ := fun v => v a
  have he : Continuous e := continuous_apply a
  have ht := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hP
  refine ⟨P.map e, (tendsto_add_atTop_iff_nat i).1 ?_⟩
  have hid (n : ℕ) : ((orderedRectangleLaw y rank hN n).map e) =
      (Q (n+i)).map (fun f => f i t) := by
    -- The padded grid identity makes the selected coordinate literal.
    rw [orderedRectangleLaw_eq_padded_map Q hQ y rank hN]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map he.measurable]
    · congr 1
    · exact (continuous_pi fun a => (continuous_eval_const _).comp (continuous_apply _)).measurable
  simpa only [Function.comp_def, hid] using ht


private theorem prefix_tight {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ℕ → ProbabilityMeasure X) (N : ℕ) :
    IsTightMeasureSet ((fun n => (P n).toMeasure) '' Iio N) := by
  -- Individual probability laws are tight; finite unions control the prefix.
  induction N with
  | zero => exact (isTightMeasureSet_singleton (μ := (P 0).toMeasure)).subset (by simp)
  | succ N ih =>
    refine (ih.union (isTightMeasureSet_singleton (μ := (P N).toMeasure))).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · exact Or.inl ⟨n, h, rfl⟩
    · exact Or.inr rfl

private theorem interval_tight (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (i m : ℕ)
    (hpoint : ∃ P : ProbabilityMeasure ℝ,
      Tendsto (fun n => (Q n).map (fun f => f i (-(m : ℝ)))) atTop (𝓝 P))
    (hmod : ∀ (ρ ε : ℝ), 0 < ρ → 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
        (Q n : Measure (ℕ → C(ℝ, ℝ)))
          {f | ∃ s t : Icc (-(m : ℝ)) (m : ℝ),
            dist s t ≤ d ∧ ρ < dist (f i s.val) (f i t.val)} ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet (range fun n => (((Q n).map (fun f => f i)).map
      (WholeLine.restrictToWindow m)).toMeasure) := by
  classical
  let a : ℝ := -(m : ℝ)
  let b : ℝ := m
  have hab : a ≤ b := by dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let R (n : ℕ) := ((Q n).map (fun f => f i)).map (WholeLine.restrictToWindow m)
  have hR : IsTightMeasureSet ((fun P : ProbabilityMeasure C(Icc a b, ℝ) => P.toMeasure) '' range R)
    := by
    -- Billingsley's interval criterion asks for point and modulus tails.
    apply (isTightMeasureSet_continuousMap_Icc_iff_provider a b hab (range R)).mpr
    constructor
    · intro ρ hρ
      -- Weak convergence makes the point-law family tight, hence bounded in probability.
      obtain ⟨P, hP⟩ := hpoint
      have hc : IsCompact (closure (range (fun n => (Q n).map (fun f => f i a)))) :=
        hP.isCompact_insert_range.of_isClosed_subset isClosed_closure
          (closure_minimal (subset_insert _ _) hP.isCompact_insert_range.isClosed)
      have ht := isTightMeasureSet_of_isCompact_closure hc
      obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ρ hρ
      obtain ⟨M, hM, hbound⟩ := hK.isBounded.exists_pos_norm_le
      refine ⟨M, hM.le, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hmap : (R n).toMeasure {f | M < |f ⟨a, le_rfl, hab⟩|} =
          ((Q n).map (fun f => f i a)).toMeasure {x | M < |x|} := by
        simp only [R, ProbabilityMeasure.toMeasure_map]
        have hs : MeasurableSet {x : ℝ | M < |x|} := (isOpen_lt continuous_const
          continuous_abs).measurableSet
        have he : Measurable (fun f : ℕ → C(ℝ, ℝ) => f i a) :=
          (ContinuousMap.measurable_eval a).comp (measurable_pi_apply i)
        have hw : MeasurableSet {f : C(Icc a b, ℝ) | M < |f ⟨a, le_rfl, hab⟩|} :=
          hs.preimage (continuous_eval_const _).measurable
        rw [Measure.map_apply (WholeLine.continuous_restrictToWindow_provider m).measurable hw,
          Measure.map_apply (measurable_pi_apply i) ((WholeLine.continuous_restrictToWindow_provider
            m).measurable hw),
          Measure.map_apply he hs]
        rfl
      rw [hmap]
      apply le_trans (measure_mono ?_) (htail _ ⟨_, ⟨n, rfl⟩, rfl⟩)
      intro x hx hxK
      exact (not_lt_of_ge (hbound x hxK)) hx
    · intro ε hε ρ hρ
      -- First choose the eventual modulus for this tolerance and budget.
      obtain ⟨q, hq, hqρ⟩ : ∃ q : ℝ, 0 < q ∧ ENNReal.ofReal q ≤ ρ := by
        by_cases h : ρ = ∞
        · exact ⟨1, zero_lt_one, h ▸ le_top⟩
        · exact ⟨ρ.toReal, ENNReal.toReal_pos hρ.ne' h, (ENNReal.ofReal_toReal h).le⟩
      obtain ⟨d, hd, htail⟩ := hmod ε q hε hq
      obtain ⟨N, hN⟩ := eventually_atTop.mp htail
      -- A compact set controls the finite prefix at the same budget.
      obtain ⟨K, hK, hKtail⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (prefix_tight R N) ρ hρ
      obtain ⟨d', hd', hdisj⟩ := exists_uniform_modulus_of_isCompact a b K hK ε hε
      -- The smaller scale works both on that compact set and in the tail.
      refine ⟨min d d', lt_min hd hd', ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · apply le_trans (measure_mono ?_) (hKtail _ ⟨n, hn, rfl⟩)
        intro f ⟨u, v, huv, hbad⟩ hf
        exact Set.disjoint_left.mp hdisj hf ⟨u, v, huv.trans (min_le_right _ _), hbad⟩
      · have hopen : IsOpen {f : C(Icc a b, ℝ) | ∃ u v, dist u v ≤ min d d' ∧ ε < dist (f u) (f v)}
        := by
          -- Fixed-pair strict increment events are open, and their union is open.
          simp only [show {f : C(Icc a b, ℝ) | ∃ u v, dist u v ≤ min d d' ∧ ε < dist (f u) (f v)}
            = ⋃ u, ⋃ v, {f | dist u v ≤ min d d' ∧ ε < dist (f u) (f v)} by
              ext f
              simp only [mem_ofPred_eq, mem_iUnion]]
          apply isOpen_iUnion fun u => isOpen_iUnion fun v => ?_
          by_cases h : dist u v ≤ min d d'
          · simpa only [h, true_and] using isOpen_lt continuous_const ((continuous_eval_const
            u).dist (continuous_eval_const v))
          · simp [h]
        have hmap : (R n).toMeasure {f | ∃ u v, dist u v ≤ min d d' ∧ ε < dist (f u) (f v)} =
            (Q n).toMeasure {f | ∃ u v : Icc a b, dist u v ≤ min d d' ∧ ε < dist (f i u.val) (f i
              v.val)} := by
          simp only [R, ProbabilityMeasure.toMeasure_map]
          rw [Measure.map_apply (WholeLine.continuous_restrictToWindow_provider m).measurable
            hopen.measurableSet,
            Measure.map_apply (measurable_pi_apply i)]
          · rfl
          · exact (WholeLine.continuous_restrictToWindow_provider m).measurable hopen.measurableSet
        rw [hmap]
        apply le_trans (measure_mono ?_) ((hN n (Nat.le_of_not_gt hn)).trans hqρ)
        rintro f ⟨u, v, huv, hbad⟩
        exact ⟨u, v, huv.trans (min_le_left _ _), hbad⟩
  simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and, R] using hR

/-- The padded melon path laws are tight under the short-increment estimate in
CH Proposition 3.6. The compact-interval criterion is
`isTightMeasureSet_continuousMap_Icc_iff_provider`; compact exhaustion and
countable products use `WholeLine.isTightMeasureSet_iff_window_restrictions_provider`
and `isTightMeasureSet_countable_pi_of_marginals`. Each finite prefix is absorbed
by a common compact set and its uniform modulus. Point tails come from the
accepted finite-grid weak limit `ordered_grid_weak_limit` and the literal
padded readout `orderedRectangleLaw_eq_padded_map`. -/
theorem rescaledMelon_padded_path_tightness
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (hmod : ∀ (i m : ℕ) (ρ ε : ℝ), 0 < ρ → 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
        (Q n : Measure (ℕ → C(ℝ, ℝ)))
          {f | ∃ s t : Icc (-(m : ℝ)) (m : ℝ),
            dist s t ≤ d ∧ ρ < dist (f i s.val) (f i t.val)} ≤ ENNReal.ofReal ε) :
    IsTightMeasureSet (range fun n => (Q n : Measure (ℕ → C(ℝ, ℝ)))) := by
  classical
  have hw (i m : ℕ) : IsTightMeasureSet
      (range fun n => (((Q n).map (fun f => f i)).map
        (WholeLine.restrictToWindow m)).toMeasure) := by
    apply interval_tight Q i m (padded_point_limit Q hQ i (-(m : ℝ)))
    by_cases hm : m = 0
    · subst m
      -- Restrict the positive-radius estimate to the singleton window.
      intro ρ ε hρ hε
      obtain ⟨d, hd, ht⟩ := hmod i 1 ρ ε hρ hε
      refine ⟨d, hd, ?_⟩
      filter_upwards [ht] with n hn
      apply (measure_mono ?_).trans hn
      rintro f ⟨s, t, hst, hbad⟩
      have hs : s.val ∈ Icc (-((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ) := by
        have := s.property
        norm_num at this
        simp only [mem_Icc, Nat.cast_one]
        constructor <;> linarith
      have ht : t.val ∈ Icc (-((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ) := by
        have := t.property
        norm_num at this
        simp only [mem_Icc, Nat.cast_one]
        constructor <;> linarith
      exact ⟨⟨s.val, hs⟩, ⟨t.val, ht⟩, hst, hbad⟩
    · exact hmod i m
  have hr (i : ℕ) : IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ℝ) => P.toMeasure) ''
        range (fun n => (Q n).map (fun f => f i))) := by
    -- Compact-window exhaustion gives tightness of each whole-line row.
    apply (WholeLine.isTightMeasureSet_iff_window_restrictions_provider _).mpr
    intro m
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using hw i m
  -- Countable product tightness does not require independent rows.
  have ht := isTightMeasureSet_countable_pi_of_marginals (fun _ : ℕ => C(ℝ, ℝ))
    (range Q) (by
      intro i
      simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using hr i)
  simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht

end PathLaws.DL
