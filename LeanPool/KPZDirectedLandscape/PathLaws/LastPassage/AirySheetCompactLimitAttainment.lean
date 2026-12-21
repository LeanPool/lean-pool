/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCompactComposition

/-! # Airy sheet compact limit attainment -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- The rational finite-data inequalities pass to one simultaneous all-real upper
inequality on the supplied joint weak limit, by
`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto` (DOV Proposition 9.2). -/
theorem airySheet_limit_upper_ae
    (Qn : ℕ → ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (Q : ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (hlim : Tendsto Qn atTop (𝓝 Q))
    (hupper : ∀ x y w : ℚ, ∀ᶠ n in atTop,
      (Qn n : Measure (Sheet × (Sheet × Sheet)))
        {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = 1) :
    ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))), ∀ x y w : ℝ,
      q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y) := by
  -- Fixed rational inequalities define closed events of eventual full mass.
  have hfixed (x y w : ℚ) :
      ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))),
        q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y) := by
    let C : Set (Sheet × (Sheet × Sheet)) :=
      {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)}
    have hC : IsClosed C := by
      apply isClosed_le <;> fun_prop
    have hs : atTop.limsup (fun n => (Qn n : Measure (Sheet × (Sheet × Sheet))) C) = 1 := by
      rw [Filter.limsup_congr (hupper x y w), limsup_const]
    apply (mem_ae_iff_prob_eq_one hC.measurableSet).mpr
    exact le_antisymm prob_le_one (hs ▸ Q.limsup_measure_closed_le_of_tendsto hlim hC)
  -- Countability makes all rational inequalities simultaneous.
  have hr : ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))), ∀ x y w : ℚ,
      q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y) := by
    apply ae_all_iff.mpr; intro x
    apply ae_all_iff.mpr; intro y
    apply ae_all_iff.mpr; intro w
    exact hfixed x y w
  filter_upwards [hr] with q hq
  intro x y w
  obtain ⟨a, _, _, ha⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨b, _, _, hb⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨c, _, _, hc⟩ := Real.exists_seq_rat_strictMono_tendsto w
  -- Continuity extends the simultaneous inequalities to every real triple.
  apply le_of_tendsto_of_tendsto
    ((q.2.1.continuous.tendsto _ |>.comp (ha.prodMk_nhds hc)).add
      (q.2.2.continuous.tendsto _ |>.comp (hc.prodMk_nhds hb)))
    (q.1.continuous.tendsto _ |>.comp (ha.prodMk_nhds hb))
  exact Filter.Eventually.of_forall fun n => hq (a n) (b n) (c n)

/-- Portmanteau transfers a lower mass bound for a fixed compact composition
window to the supplied weak limit, using `airySheetCompactComposition_eq_isClosed`
(DOV Proposition 9.2). -/
theorem airySheet_limit_compact_mass
    (Qn : ℕ → ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (Q : ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (hlim : Tendsto Qn atTop (𝓝 Q)) (K : Set (ℝ × ℝ))
    (R : ℝ) (hR : 0 ≤ R) (a : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, a ≤ (Qn n : Measure (Sheet × (Sheet × Sheet)))
      {q | ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}) :
    a ≤ (Q : Measure (Sheet × (Sheet × Sheet)))
      {q | ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} := by
  -- The fixed-window equality event is closed, so Portmanteau bounds its limsup.
  have hc := airySheetCompactComposition_eq_isClosed R hR K
  have hl := Q.limsup_measure_closed_le_of_tendsto hlim hc
  have ha : a ≤ atTop.limsup (fun n => (Qn n : Measure (Sheet × (Sheet × Sheet)))
      {q | ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}) := by
    have hm := limsup_le_limsup hbound
    simpa only [limsup_const] using hm
  exact ha.trans hl

/-- Tight fixed-window equalities give a window witness almost surely on a
single endpoint set, by `airySheet_limit_compact_mass` (DOV Proposition 9.2). -/
theorem airySheet_limit_compact_window_ae
    (Qn : ℕ → ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (Q : ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (hlim : Tendsto Qn atTop (𝓝 Q)) (K : Set (ℝ × ℝ))
    (hwindow : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ᶠ n in atTop, 1 - ENNReal.ofReal η ≤
        (Qn n : Measure (Sheet × (Sheet × Sheet)))
          {q | ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}) :
    ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))),
      ∃ R : ℝ, ∃ hR : 0 ≤ R,
        ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p := by
  classical
  -- Choose one deterministic window for each error in a sequence tending to zero.
  let η : ℕ → ℝ := fun j => 1 / (j + 1)
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  choose R hR hbound using fun j => hwindow (η j) (hη j)
  let C : ℕ → Set (Sheet × (Sheet × Sheet)) := fun j =>
    {q | ∀ p ∈ K, q.1 p = airySheetCompactComposition (R j) (hR j) q.2.1 q.2.2 p}
  have hc (j : ℕ) : IsClosed (C j) := airySheetCompactComposition_eq_isClosed _ _ _
  have hmass (j : ℕ) : 1 - ENNReal.ofReal (η j) ≤
      (Q : Measure (Sheet × (Sheet × Sheet))) (⋃ j, C j) :=
    (airySheet_limit_compact_mass Qn Q hlim K (R j) (hR j) _ (hbound j)).trans
      (measure_mono (Set.subset_iUnion C j))
  -- The union need not be increasing: its mass dominates every constituent.
  have ht : Tendsto (fun j => 1 - ENNReal.ofReal (η j)) atTop (𝓝 1) := by
    have htη : Tendsto η atTop (𝓝 0) := by
      simpa only [η] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0))
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htη
    simpa only [ENNReal.ofReal_zero, tsub_zero, Function.comp_def] using
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp he
  have hu : (Q : Measure (Sheet × (Sheet × Sheet))) (⋃ j, C j) = 1 :=
    le_antisymm prob_le_one (le_of_tendsto ht (Eventually.of_forall hmass))
  have hae := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun j => (hc j).measurableSet)).mpr hu
  filter_upwards [hae] with q hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
  exact ⟨R j, hR j, hj⟩

/-- The finite rational inequalities and compact-window estimates imply simultaneous
attained composition under the supplied joint weak limit (DOV Proposition 9.2).
It uses `airySheetCompactComposition_attains`; the finite-data estimates remain
inputs to be established by localization. -/
theorem airySheet_limit_attained_composition_ae
    (Qn : ℕ → ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (Q : ProbabilityMeasure (Sheet × (Sheet × Sheet)))
    (hlim : Tendsto Qn atTop (𝓝 Q))
    (hupper : ∀ x y w : ℚ, ∀ᶠ n in atTop,
      (Qn n : Measure (Sheet × (Sheet × Sheet)))
        {q | q.2.1 (x, w) + q.2.2 (w, y) ≤ q.1 (x, y)} = 1)
    (hwindow : ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ᶠ n in atTop, 1 - ENNReal.ofReal η ≤
        (Qn n : Measure (Sheet × (Sheet × Sheet)))
          {q | ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
            q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p}) :
    ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))), ∀ x y : ℝ,
      ∃ w : ℝ, q.1 (x, y) = q.2.1 (x, w) + q.2.2 (w, y) ∧
        ∀ v : ℝ, q.2.1 (x, v) + q.2.2 (v, y) ≤ q.1 (x, y) := by
  -- Intersect the full-mass window events over the countable endpoint squares.
  have hsquare : ∀ᵐ q ∂(Q : Measure (Sheet × (Sheet × Sheet))), ∀ m : ℕ,
      ∃ R : ℝ, ∃ hR : 0 ≤ R,
        ∀ p ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m,
          q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p := by
    apply ae_all_iff.mpr
    intro m
    exact airySheet_limit_compact_window_ae Qn Q hlim _ (hwindow m)
  filter_upwards [airySheet_limit_upper_ae Qn Q hlim hupper, hsquare] with q hq hs
  intro x y
  -- Every endpoint pair lies in an integer square; choose its window witness.
  obtain ⟨m, hm⟩ := exists_nat_gt (max |x| |y|)
  have hx : |x| ≤ (m : ℝ) := (le_max_left _ _).trans hm.le
  have hy : |y| ≤ (m : ℝ) := (le_max_right _ _).trans hm.le
  have hp : (x, y) ∈ Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m :=
    ⟨abs_le.mp hx, abs_le.mp hy⟩
  obtain ⟨R, hR, heq⟩ := hs m
  -- A maximizer in that window gives equality; the all-real upper inequality
  -- makes it a maximizer over every seam.
  obtain ⟨w, _, hw, _⟩ := airySheetCompactComposition_attains R hR q.2.1 q.2.2 (x, y)
  exact ⟨w, (heq (x, y) hp).trans hw, fun v => hq x y v⟩

end PathLaws.DL
