/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortSliceTail

/-! Inversion of the normalized short-slice threshold. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

-- Threshold inversion.
private theorem short_slice_inverse_threshold (M a : ℝ) (hM : 0 < M) (ha : 0 ≤ a) :
    let m := min (a / 2) (M * Real.sqrt (a / 2))
    0 ≤ m ∧ m + m ^ (2 : ℕ) / M ^ (2 : ℕ) ≤ a := by
  dsimp only
  have hx : 0 ≤ a / 2 := by positivity
  have hs : 0 ≤ Real.sqrt (a / 2) := Real.sqrt_nonneg _
  have hm : 0 ≤ min (a / 2) (M * Real.sqrt (a / 2)) :=
    le_min hx (mul_nonneg hM.le hs)
  refine ⟨hm, ?_⟩
  have hm1 : min (a / 2) (M * Real.sqrt (a / 2)) ≤ a / 2 := min_le_left _ _
  have hm2 : min (a / 2) (M * Real.sqrt (a / 2)) ≤ M * Real.sqrt (a / 2) := min_le_right _ _
  have hsquare : (min (a / 2) (M * Real.sqrt (a / 2))) ^ (2 : ℕ) ≤
      (M * Real.sqrt (a / 2)) ^ (2 : ℕ) := by nlinarith
  have hM2 : 0 < M ^ (2 : ℕ) := by positivity
  have hroot : (Real.sqrt (a / 2)) ^ (2 : ℕ) = a / 2 := Real.sq_sqrt hx
  have hdiv : (min (a / 2) (M * Real.sqrt (a / 2))) ^ (2 : ℕ) / M ^ (2 : ℕ) ≤ a / 2 := by
    apply (div_le_iff₀ hM2).2
    nlinarith [hsquare, hroot]
  linarith

-- The inverse retains both regimes of the three-halves tail.
private theorem short_slice_inverse_power (M a : ℝ) (hM : 0 < M) (ha : 0 ≤ a) :
    min ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ((1 / 2 : ℝ) ^ ((3 : ℝ) / 4)) *
      min (a ^ ((3 : ℝ) / 2)) (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)) ≤
      (min (a / 2) (M * Real.sqrt (a / 2))) ^ ((3 : ℝ) / 2) := by
  have hx : 0 ≤ a / 2 := by positivity
  have h1 : (a / 2) ^ ((3 : ℝ) / 2) =
      (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 2) := by
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring, Real.mul_rpow (by norm_num) ha]
  have h2 : (M * Real.sqrt (a / 2)) ^ ((3 : ℝ) / 2) =
      (1 / 2 : ℝ) ^ ((3 : ℝ) / 4) *
        (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)) := by
    rw [Real.mul_rpow hM.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx]
    norm_num only [show (1 : ℝ) / 2 * (3 / 2) = 3 / 4 by norm_num]
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring, Real.mul_rpow (by norm_num) ha]
    ring
  rcases le_total (a / 2) (M * Real.sqrt (a / 2)) with h | h
  · rw [min_eq_left h, h1]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) (by positivity)
  · rw [min_eq_right h, h2]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity) (by positivity)

/-- The simultaneous normalized short-slice probability has the inverted
 two-regime tail (`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route
 Step 6), by inversion of `brownian_short_slice_tail`. -/
theorem brownian_short_slice_inverted_tail :
    ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ a : ℝ, 0 ≤ a →
        let N : ℝ := n.val
        let M := N ^ ((1 : ℝ) / 3)
        let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
          C + a < N ^ ((1 : ℝ) / 6) *
            (shortExitBulkValue n 0 t zero_le g - Real.sqrt N * (1 + (t : ℝ)))}
        MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤
          A * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
            (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4))) := by
  obtain ⟨A, c, C, hA, hc, hC, htail⟩ := brownian_short_slice_tail
  let k : ℝ := min ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ((1 / 2 : ℝ) ^ ((3 : ℝ) / 4))
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨A, c * k, C, hA, mul_pos hc hk, hC, ?_⟩
  intro n P _ hBrown hind a ha
  dsimp only
  let M : ℝ := (n.val : ℝ) ^ ((1 : ℝ) / 3)
  let m : ℝ := min (a / 2) (M * Real.sqrt (a / 2))
  have hM : 0 < M := by dsimp [M]; positivity
  -- Threshold inversion and powers.
  have hm := short_slice_inverse_threshold M a hM ha
  have hp := short_slice_inverse_power M a hM ha
  change 0 ≤ m ∧ m + m ^ (2 : ℕ) / M ^ (2 : ℕ) ≤ a at hm
  change k * min (a ^ ((3 : ℝ) / 2)) (M ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)) ≤
    m ^ ((3 : ℝ) / 2) at hp
  -- Event containment and measurability.
  have hmeas := measurableSet_brownian_short_slice n (C + a) 0 (by linarith) (le_refl 0)
  norm_num at hmeas
  refine ⟨measurableSet_setOfPred.mpr hmeas, ?_⟩
  let : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hBrown hind
  have hsub : {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      C + a < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))} ⊆
      {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ) < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))} := by
    rintro g ⟨t, ht⟩
    exact ⟨t, by linarith [hm.2]⟩
  -- Probability tail.
  have ht := (htail n P hBrown hind m hm.1).2
  change (rectangleBrownianInputLaw n P).real _ ≤ A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) at ht
  calc
    _ ≤ (rectangleBrownianInputLaw n P).real _ := MeasureTheory.measureReal_mono hsub
    _ ≤ A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := ht
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hp hc.le]

end PathLaws.DL
end
