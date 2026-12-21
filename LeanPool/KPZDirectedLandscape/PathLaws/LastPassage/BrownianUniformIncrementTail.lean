/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkIncrementTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFarIncrementTail
import Mathlib.Tactic

/-! Uniform finite Brownian increment tails, Brownian tail route Step 5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- Uniform finite increment tail at positive duration, with the corrected time
order in DOV `P:dyson-tails`. -/
theorem brownian_bulk_increment_uniform_tail (A : ℝ) (hA : 0 < A) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (h : ℝ≥0), 0 < h →
        (h : ℝ) ≤ A * (n.val : ℝ) ^ ((2 : ℝ) / 3) → ∀ (m : ℝ), 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
          |shortExitBulkValue n 0 ((n.val : ℝ≥0) + h) zero_le g -
            shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  let C : ℝ := max 4 (2 * Real.sqrt A)
  let M : ℝ := max 1 (4 * A ^ ((3 : ℝ) / 2))
  let k : ℝ := min 1 (min (1 / (4 * Real.sqrt A))
    (1 / (2 * Real.sqrt (1 + A) * C ^ ((2 : ℝ) / 3))))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := min_le_left _ _
  have hkA : k * Real.sqrt A ≤ 1 / 4 := by
    have hk' : k ≤ 1 / (4 * Real.sqrt A) := (min_le_right _ _).trans (min_le_left _ _)
    have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    have := mul_le_mul_of_nonneg_right hk' hs.le
    field_simp at this
    nlinarith only [this]
  have hkC : k * C ^ ((2 : ℝ) / 3) ≤ 1 / (2 * Real.sqrt (1 + A)) := by
    have hk' : k ≤ 1 / (2 * Real.sqrt (1 + A) * C ^ ((2 : ℝ) / 3)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hp : 0 < C ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hC _
    have hs : 0 < 2 * Real.sqrt (1 + A) := by positivity
    apply (le_div_iff₀ hs).2
    have hh := mul_le_mul_of_nonneg_right hk' hp.le
    have he : 1 / (2 * Real.sqrt (1 + A) * C ^ ((2 : ℝ) / 3)) *
        C ^ ((2 : ℝ) / 3) = 1 / (2 * Real.sqrt (1 + A)) := by field_simp
    rw [he] at hh
    exact (le_div_iff₀ hs).1 hh
  let c : ℝ := min (k ^ 3 / 128) (1 / 8)
  let K : ℝ := 4 * Real.exp (c * M ^ ((3 : ℝ) / 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hc1 : c ≤ k ^ 3 / 128 := min_le_left _ _
  have hc2 : c ≤ 1 / 8 := min_le_right _ _
  have hM : 1 ≤ M := le_max_left _ _
  have hMlarge : 4 * A ^ ((3 : ℝ) / 2) ≤ M := le_max_right _ _
  have hMP : 0 ≤ M ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hK4 : 4 ≤ K := by
    dsimp [K]
    have := Real.one_le_exp (mul_nonneg hc.le hMP)
    nlinarith only [this]
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind h hh hscale m hm
  let ν := rectangleBrownianInputLaw n P
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  by_cases hmM : m ≤ M
  · -- Bounded thresholds are absorbed into the prefactor.
    have hp : m ^ ((3 : ℝ) / 2) ≤ M ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hm hmM (by norm_num)
    have he : 1 ≤ Real.exp (c * M ^ ((3 : ℝ) / 2)) *
        Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith only [hc, hp]
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
        dsimp [K]
        nlinarith only [he]
  · have hm1 : 1 ≤ m := hM.trans (le_of_lt (lt_of_not_ge hmM))
    have hmL : 4 * A ^ ((3 : ℝ) / 2) ≤ m := hMlarge.trans (le_of_lt (lt_of_not_ge hmM))
    have hp : m ^ ((3 : ℝ) / 2) ≤ m ^ 2 := by
      have hp' := Real.rpow_le_rpow_of_exponent_le hm1 (show (3 : ℝ) / 2 ≤ 2 by norm_num)
      convert hp' using 1; norm_num [Real.rpow_natCast]
    have hp0 : 0 ≤ m ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hm _
    have hβ : Real.sqrt ((n.val : ℝ) / ((n.val : ℝ) + (h : ℝ))) * (h : ℝ) ≤ (h : ℝ) := by
      have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
      have hs : Real.sqrt ((n.val : ℝ) / ((n.val : ℝ) + (h : ℝ))) ≤ 1 := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        exact (div_le_one (by positivity)).2 (by linarith [h.2])
      exact le_trans (mul_le_mul_of_nonneg_right hs h.2) (by ring_nf; exact le_rfl)
    by_cases hmC : m ≤ C * Real.sqrt (n.val : ℝ)
    · -- The moderate range has Gaussian decay.
      have ht := brownian_bulk_increment_moderate_tail n P hB hind A C k m h (h : ℝ)
        hA hC hk hk1 hkA hkC hh hscale hm1 hmL hmC hβ le_rfl
      have he : Real.exp (-(k ^ 3 * m ^ 2) / 128) ≤
          Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_right hc1 hp0
        have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ k ^ 3 / 128 by positivity)
        nlinarith only [h1, h2]
      calc
        _ ≤ 4 * Real.exp (-(k ^ 3 * m ^ 2) / 128) := ht
        _ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
          have := Real.exp_pos (-c * m ^ ((3 : ℝ) / 2))
          nlinarith only [he, hK4, this]
    · -- The far range has Gaussian decay as well.
      have ht := brownian_bulk_increment_far_tail_centered n P hB hind (n.val : ℝ≥0)
        h hh A hA hscale m (le_of_lt (lt_of_not_ge hmC))
      have he : Real.exp (-(m ^ 2) / 8) ≤ Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_right hc2 hp0
        nlinarith only [h1, hp]
      calc
        _ ≤ 2 * Real.exp (-(m ^ 2) / 8) := ht
        _ ≤ K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
          have := Real.exp_pos (-c * m ^ ((3 : ℝ) / 2))
          nlinarith only [he, hK4, this]

/-- The strict increment event also has the bound at zero duration. This is
the corrected time order in DOV `P:dyson-tails`. -/
theorem brownian_bulk_increment_uniform_strict_tail (A : ℝ) (hA : 0 < A) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (h : ℝ≥0),
        (h : ℝ) ≤ A * (n.val : ℝ) ^ ((2 : ℝ) / 3) → ∀ (m : ℝ), 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) <
          |shortExitBulkValue n 0 ((n.val : ℝ≥0) + h) zero_le g -
            shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_bulk_increment_uniform_tail A hA
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind h hscale m hm
  by_cases hh : h = 0
  · subst h
    simp only [NNReal.coe_zero, add_zero, sub_self, Real.sqrt_zero, mul_zero, abs_zero,
      lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    positivity
  · have hp : 0 < h := pos_iff_ne_zero.mpr hh
    have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
      isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
    calc
      (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) < |shortExitBulkValue n 0
        ((n.val : ℝ≥0) + h) zero_le g - shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)|}
        ≤ (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
          |shortExitBulkValue n 0 ((n.val : ℝ≥0) + h) zero_le g -
            shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)|} :=
        by
          apply measureReal_mono
          intro g hg
          change m * Real.sqrt (h : ℝ) < |shortExitBulkValue n 0 ((n.val : ℝ≥0) + h) zero_le g -
            shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)| at hg
          change m * Real.sqrt (h : ℝ) ≤ |shortExitBulkValue n 0 ((n.val : ℝ≥0) + h) zero_le g -
            shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - (h : ℝ)|
          exact le_of_lt hg
          exact measure_ne_top _ _
      _ ≤ _ := ht n P hB hind h hp hscale m hm

end PathLaws.DL

end
