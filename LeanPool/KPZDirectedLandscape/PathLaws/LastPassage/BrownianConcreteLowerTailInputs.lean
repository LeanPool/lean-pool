/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteWrongExit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMixedLowerTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLowerTailRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Concrete lower-tail inputs

The threshold and vertical-winner bounds for Brownian tail route, Step 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem rate_integral (T m : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => T * u + m / u) volume a b ∧
    (∫ u in a..b, T * u + m / u) =
      T / 2 * (b ^ 2 - a ^ 2) + m * Real.log (b / a) := by
  refine ⟨PathLaws.LastPassage.brownian_rate_intervalIntegrable T m ha hb, ?_⟩
  have hi : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  have hj : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a b :=
    (continuousOn_id.inv₀ (fun u hu => ne_of_gt
      (lt_of_lt_of_le (lt_min ha hb) hu.1))).intervalIntegrable
  change (∫ u in a..b, T * u + m * u⁻¹) = _
  rw [intervalIntegral.integral_add (hi.const_mul T) (hj.const_mul m),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_inv_of_pos ha hb]
  ring

private theorem coupled_moment (n : ℕ+) (T : ℝ≥0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    IntervalIntegrable (fun u : ℝ => (T : ℝ) * u + (n.val : ℝ) / u) volume b a ∧
    Integrable (fun eg => Real.exp ((b - a) * coupledRectangleValue n a b hb T eg)) μ₁ ∧
      (∫ eg, Real.exp ((b - a) * coupledRectangleValue n a b hb T eg) ∂μ₁) =
        Real.exp (-(∫ u in b..a, (T : ℝ) * u + (n.val : ℝ) / u)) := by
  -- Transport the exact moment and its integrability to the common input.
  have hm := integrable_integral_log_exp_rateRectangleValue n T a b ha hb P hB hind
  have hmap := rectangle_input_map_verticalRescaling n b hb P hB hind
  have hf : Measurable (fun eg => Real.exp ((b - a) * rateRectangleValue n a T eg)) :=
    ((measurable_rateRectangleValue n a T).const_mul (b - a)).exp
  have hint : Integrable (fun eg => Real.exp ((b - a) * coupledRectangleValue n a b hb T eg))
      ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable
      (measurable_rectangleVerticalRescaling n b hb).aemeasurable).mp
    rw [hmap]
    exact hm.1
  refine ⟨PathLaws.LastPassage.brownian_rate_intervalIntegrable (T : ℝ) (n.val : ℝ) hb ha,
    hint, ?_⟩
  unfold coupledRectangleValue
  rw [← integral_map (measurable_rectangleVerticalRescaling n b hb).aemeasurable
    hf.aestronglyMeasurable, hmap, hm.2.1, ← (rate_integral (T : ℝ) (n.val : ℝ) ha hb).2,
    intervalIntegral.integral_symm]

/-- The concrete mixed rectangle satisfies the threshold estimate in Brownian tail route, Step 4. -/
theorem brownian_concrete_lower_tail_threshold (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 < m)
    (_hsmall : Real.sqrt m * (n.val : ℝ) ^ ((2 : ℝ) / 3) ≤ (n.val : ℝ) / 4) :
    let N := (n.val : ℝ)
    let T := (n.val : ℝ≥0)
    let p := Real.sqrt m * N ^ ((2 : ℝ) / 3)
    let x := m * N ^ ((1 : ℝ) / 3)
    let «λ» := (1 / 32 : ℝ) * (p / N)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let hb : 0 < b := by positivity
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | coupledRectangleValue n a b hb T eg ≤ 2 * N - x / 2} ≤
      Real.exp (-(m ^ ((3 : ℝ) / 2) / 64)) := by
  dsimp only
  let N : ℝ := n.val
  let T : ℝ≥0 := n.val
  let p := Real.sqrt m * N ^ ((2 : ℝ) / 3)
  let x := m * N ^ ((1 : ℝ) / 3)
  let «λ» := (1 / 32 : ℝ) * (p / N)
  let a := 1 + 2 * «λ»
  let b := 1 + «λ»
  have hn : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hp : 0 < p := (PathLaws.LastPassage.brownian_lower_tail_scale_identities hm hn).1
  have hl : 0 < «λ» := by dsimp [«λ»]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hba : b ≤ a := by dsimp [a, b]; linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
  have hmoment := coupled_moment n T a b ha hb P hB hind
  have hs : b - a = -(a - b) := by ring
  rw [hs] at hmoment
  have ht := PathLaws.LastPassage.brownian_mixed_lower_tail μ₁
    (coupledRectangleValue n a b hb T) N a b x hn hb hba hx hmoment.2.1 (by
      simpa [T, N] using hmoment.2.2.le)
  have hscale := PathLaws.LastPassage.brownian_lower_tail_tilt_scale hm hn (1 / 32)
  change (1 / 32 : ℝ) * p / N * x / 2 = _ at hscale
  have he : -(a - b) * x / 2 = -(m ^ ((3 : ℝ) / 2) / 64) := by
    dsimp [a, b, «λ»]
    convert congrArg Neg.neg hscale using 1 <;> ring
  rw [he] at ht
  exact ht

/-- The vertical-winner event has the cubic bound in Brownian tail route, Step 4. -/
theorem brownian_concrete_lower_tail_vertical_winner (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 < m)
    (hsmall : Real.sqrt m * (n.val : ℝ) ^ ((2 : ℝ) / 3) ≤ (n.val : ℝ) / 4) :
    let N := (n.val : ℝ)
    let T := (n.val : ℝ≥0)
    let p := Real.sqrt m * N ^ ((2 : ℝ) / 3)
    let «λ» := (1 / 32 : ℝ) * (p / N)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let hb : 0 < b := by positivity
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
    μ₁.real {eg | rectangleHorizontalValue n a T eg.2 ≤ rectangleVerticalValue n b hb T eg} ≤
      Real.exp (-(m ^ ((3 : ℝ) / 2) / (128 * 32^3))) := by
  dsimp only
  let N : ℝ := n.val
  let T : ℝ≥0 := n.val
  let p := Real.sqrt m * N ^ ((2 : ℝ) / 3)
  let «λ» := (1 / 32 : ℝ) * (p / N)
  let a := 1 + 2 * «λ»
  let b := 1 + «λ»
  have hn : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have ht : 0 < T := by dsimp [T]; exact_mod_cast n.pos
  have hp : 0 < p := (PathLaws.LastPassage.brownian_lower_tail_scale_identities hm hn).1
  have hl : 0 < «λ» := by dsimp [«λ»]; positivity
  have hb : 0 < b := by dsimp [b]; linarith
  have hba : b ≤ a := by dsimp [a, b]; linarith
  have hlbound : «λ» ≤ (1 : ℝ) / 2 := by
    change p ≤ N / 4 at hsmall
    dsimp [«λ»]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).2
    nlinarith only [hsmall, hn]
  have hchar : Real.sqrt ((n.val : ℝ) / (T : ℝ)) = 1 := by
    change Real.sqrt (N / N) = 1
    rw [div_self hn.ne', Real.sqrt_one]
  have hw := brownian_concrete_wrong_exit_probability_above n T ht P hB hind «λ» hl (by
    rw [hchar]; exact hlbound)
  dsimp only at hw
  simp only [hchar] at hw
  have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod (rectangleBrownianInputLaw n P)
  -- Monotonicity includes ties on the same common input.
  have hsub : {eg | rectangleHorizontalValue n a T eg.2 ≤ rectangleVerticalValue n b hb T eg} ⊆
      {eg | rectangleHorizontalValue n b T eg.2 ≤ rectangleVerticalValue n b hb T eg} := by
    intro eg heg
    exact (rectangleHorizontalValue_mono n T eg.2 hba).trans heg
  have hmeasure := measureReal_mono (μ := μ₁) hsub
  have hscale := (PathLaws.LastPassage.brownian_lower_tail_scale_identities hm hn).2.2.1
  change p ^ 3 / N ^ 2 = _ at hscale
  have he : -(T : ℝ) * «λ» ^ 3 / (128 * 1) =
      -(m ^ ((3 : ℝ) / 2) / (128 * 32^3)) := by
    change -N * «λ» ^ 3 / (128 * 1) = _
    dsimp [«λ»]
    rw [← hscale]
    field_simp
  rw [he] at hw
  exact hmeasure.trans hw

end PathLaws.DL

end
