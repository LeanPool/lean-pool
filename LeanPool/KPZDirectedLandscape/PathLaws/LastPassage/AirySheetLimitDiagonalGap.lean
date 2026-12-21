/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCompactLimitAttainment

/-! # Airy sheet limit diagonal gap -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- An auxiliary gap event for the Lean proof of DOV Proposition 9.2.
The exterior guard on the bounded window `[-M,M]` is fixed independently
of the sheets. -/
def airySheetDiagonalGap (x R : ℝ) (M : ℕ) (η : ℝ) : Set (Sheet × Sheet) :=
  {q | ∀ w : ℝ, w ∈ Set.Icc (-(M : ℝ)) (M : ℝ) → R ≤ |w - x| →
    q.1 (x, w) + q.2 (w, x) + η ≤ q.1 (x, x) + q.2 (x, x)}

/-- The auxiliary bounded-window event is closed by intersection of the
closed evaluation inequalities. -/
theorem airySheetDiagonalGap_isClosed (x R : ℝ) (M : ℕ) (η : ℝ) :
    IsClosed (airySheetDiagonalGap x R M η) := by
  let I : Type := {w : ℝ // w ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧ R ≤ |w - x|}
  have heq : airySheetDiagonalGap x R M η =
      ⋂ w : I, {q : Sheet × Sheet |
        q.1 (x, w) + q.2 (w, x) + η ≤ q.1 (x, x) + q.2 (x, x)} := by
    ext q
    constructor
    · intro hq
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w
      exact hq w w.property.1 w.property.2
    · intro hq
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hq
      intro w hw hg
      exact hq ⟨w, hw, hg⟩
  rw [heq]
  apply isClosed_iInter
  intro w
  apply isClosed_le
  · exact (((continuous_eval_const (x, (w : ℝ))).comp continuous_fst).add
      ((continuous_eval_const ((w : ℝ), x)).comp continuous_snd)).add
      (continuous_const : Continuous (fun _ : Sheet × Sheet => η))
  · exact ((continuous_eval_const (x, x)).comp continuous_fst).add
      ((continuous_eval_const (x, x)).comp continuous_snd)

/-- A positive diagonal gap passes through joint weak convergence. For each
integer center and error, the finite laws provide one radius whose bounded-window
gap bound is eventual for every window size. In this auxiliary argument
for DOV Proposition 9.2, `hfinite` supplies the separate finite gap
estimate and Portmanteau and continuity from above transfer it. -/
theorem airySheet_limit_diagonal_gap_ae
    (Qn : ℕ → ProbabilityMeasure (Sheet × Sheet))
    (Q : ProbabilityMeasure (Sheet × Sheet))
    (hlim : Tendsto Qn atTop (𝓝 Q))
    (hfinite : ∀ x : ℤ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ M : ℕ, ∀ᶠ n in atTop,
        1 - ENNReal.ofReal ε ≤
          (Qn n : Measure (Sheet × Sheet)) (airySheetDiagonalGap (x : ℝ) R M 1)) :
    ∀ᵐ q ∂(Q : Measure (Sheet × Sheet)), ∀ x : ℤ,
      ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ,
        R ≤ |w - (x : ℝ)| →
          q.1 (x, w) + q.2 (w, x) + 1 ≤ q.1 (x, x) + q.2 (x, x) := by
  classical
  have hfixed (x : ℤ) (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, 0 ≤ R ∧
        1 - ENNReal.ofReal ε ≤
          (Q : Measure (Sheet × Sheet)) (⋂ M : ℕ, airySheetDiagonalGap (x : ℝ) R M 1) := by
    -- Keep one radius fixed while intersecting over all bounded windows.
    obtain ⟨R, hR, hbound⟩ := hfinite x ε hε
    have hclosed (M : ℕ) : IsClosed (airySheetDiagonalGap (x : ℝ) R M 1) :=
      airySheetDiagonalGap_isClosed _ _ _ _
    have hmass (M : ℕ) : 1 - ENNReal.ofReal ε ≤
        (Q : Measure (Sheet × Sheet)) (airySheetDiagonalGap (x : ℝ) R M 1) := by
      have hl := Q.limsup_measure_closed_le_of_tendsto hlim (hclosed M)
      have hb : 1 - ENNReal.ofReal ε ≤ atTop.limsup
          (fun n => (Qn n : Measure (Sheet × Sheet))
            (airySheetDiagonalGap (x : ℝ) R M 1)) := by
        have hm := limsup_le_limsup (hbound M)
        simpa only [limsup_const] using hm
      exact hb.trans hl
    have hanti : Antitone (fun M : ℕ => airySheetDiagonalGap (x : ℝ) R M 1) := by
      intro m n hmn q hq w hw hguard
      apply hq w
      · have hmnr : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        exact ⟨(neg_le_neg hmnr).trans hw.1, hw.2.trans hmnr⟩
      · exact hguard
    have hcont := hanti.measure_iInter (μ := (Q : Measure (Sheet × Sheet)))
      (fun M => (hclosed M).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
    refine ⟨R, hR, ?_⟩
    rw [hcont]
    exact le_iInf hmass
  have hfor (x : ℤ) : ∀ᵐ q ∂(Q : Measure (Sheet × Sheet)),
      ∃ R : ℝ, 0 ≤ R ∧ ∀ w : ℝ,
        R ≤ |w - (x : ℝ)| →
          q.1 (x, w) + q.2 (w, x) + 1 ≤ q.1 (x, x) + q.2 (x, x) := by
    -- Let the error tend to zero to obtain an almost-sure finite radius.
    let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
    choose R hR hmass using fun j => hfixed x (ε j) (hε j)
    let E : ℕ → Set (Sheet × Sheet) := fun j =>
      ⋂ M : ℕ, airySheetDiagonalGap (x : ℝ) (R j) M 1
    have hmeas (j : ℕ) : MeasurableSet (E j) :=
      MeasurableSet.iInter fun M => (airySheetDiagonalGap_isClosed _ _ _ _).measurableSet
    have hmassUnion (j : ℕ) : 1 - ENNReal.ofReal (ε j) ≤
        (Q : Measure (Sheet × Sheet)) (⋃ j, E j) :=
      (hmass j).trans (measure_mono (Set.subset_iUnion E j))
    have htη : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0))
    have ht : Tendsto (fun j => 1 - ENNReal.ofReal (ε j)) atTop (𝓝 1) := by
      have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htη
      simpa only [ENNReal.ofReal_zero, tsub_zero, Function.comp_def] using
        (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp he
    have hprob : (Q : Measure (Sheet × Sheet)) (⋃ j, E j) = 1 :=
      le_antisymm prob_le_one (le_of_tendsto ht (Eventually.of_forall hmassUnion))
    have hae := (mem_ae_iff_prob_eq_one
      (MeasurableSet.iUnion hmeas)).mpr hprob
    filter_upwards [hae] with q hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    have hj' : q ∈ ⋂ M : ℕ, airySheetDiagonalGap (x : ℝ) (R j) M 1 := by
      change q ∈ E j at hj
      exact hj
    refine ⟨R j, hR j, ?_⟩
    intro w hw
    obtain ⟨M, hM⟩ := exists_nat_gt (max |w| |(x : ℝ)|)
    have hqM : q ∈ airySheetDiagonalGap (x : ℝ) (R j) M 1 :=
      (Set.mem_iInter.mp hj') M
    change ∀ w : ℝ, w ∈ Set.Icc (-(M : ℝ)) (M : ℝ) →
      R j ≤ |w - (x : ℝ)| →
      q.1 (x, w) + q.2 (w, x) + 1 ≤ q.1 (x, x) + q.2 (x, x) at hqM
    have hwM : w ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := by
      rw [Set.mem_Icc]
      have hwabs : |w| < (M : ℝ) := (le_max_left _ _).trans_lt hM
      constructor <;> have := abs_le.mp (le_of_lt hwabs) <;> linarith
    exact hqM w hwM hw
  apply ae_all_iff.mpr
  intro x
  exact hfor x

end PathLaws.DL
