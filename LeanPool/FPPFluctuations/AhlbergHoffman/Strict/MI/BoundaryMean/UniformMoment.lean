/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.BoxMoments

/-!
# Uniform second-moment control for normalized boundary deviations

The square of the largest centered column fluctuation is bounded by the sum of the centered
squares.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

/-- Sum of squared deviations of the column costs from their means. -/
def columnFluctuationSq (P : Measure Config) (N : ℕ) (ω : Config) : ℝ :=
  ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (columnCost N i ω - ∫ η, columnCost N i η ∂P) ^ 2

theorem columnFluctuationSq_nonneg (P : Measure Config) (N : ℕ) (ω : Config) :
    0 ≤ columnFluctuationSq P N ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_centered_column_le (P : Measure Config) (N : ℕ) (ω : Config)
    {i : ℤ} (hi : |i| ≤ N) :
    |columnCost N i ω - ∫ η, columnCost N i η ∂P| ≤ √(columnFluctuationSq P N ω) := by
  have hs : (columnCost N i ω - ∫ η, columnCost N i η ∂P) ^ 2 ≤
      columnFluctuationSq P N ω := Finset.single_le_sum
        (f := fun i => (columnCost N i ω - ∫ η, columnCost N i η ∂P) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_Icc.2 (abs_le.1 hi))
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem integrable_columnFluctuationSq (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) :
    Integrable (columnFluctuationSq P N) P :=
  integrable_finsetSum _ fun i _ =>
    ((memLp_columnCost hP hMoment N i).sub (memLp_const _)).integrable_sq

theorem integral_columnFluctuationSq_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, columnFluctuationSq P N ω ∂P ≤
      42 * (N : ℝ) ^ 2 * (localSecondMoment P).toReal := by
  unfold columnFluctuationSq
  have hcenter i : Integrable (fun ω =>
      (columnCost N i ω - ∫ η, columnCost N i η ∂P) ^ 2) P :=
    ((memLp_columnCost hP hMoment N i).sub (memLp_const _)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hcenter i)]
  have hcard : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  have heq i : (∫ ω, (columnCost N i ω - ∫ η, columnCost N i η ∂P) ^ 2 ∂P) =
      variance (columnCost N i) P :=
    (variance_eq_integral (memLp_columnCost hP hMoment N i).aemeasurable).symm
  simp_rw [heq]
  calc ∑ i ∈ Finset.Icc (-(N : ℤ)) N, variance (columnCost N i) P
      ≤ ∑ _i ∈ Finset.Icc (-(N : ℤ)) N, 14 * N * (localSecondMoment P).toReal :=
        Finset.sum_le_sum fun i _ => variance_columnCost_le hP hMoment N i
    _ ≤ 42 * (N : ℝ) ^ 2 * (localSecondMoment P).toReal := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
      calc ((2 * (N : ℝ) + 1) * (14 * N * (localSecondMoment P).toReal))
          ≤ (3 * N) * (14 * N * (localSecondMoment P).toReal) :=
            mul_le_mul_of_nonneg_right (by linarith only [hNr]) (by positivity)
        _ = _ := by ring

theorem boundaryDeviation_le_coordinate_bound (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) {B : ℝ} (hB : 0 ≤ B) (hμB : ∀ x, μ.val x ≤ B * ‖x‖)
    (N : ℕ) (ω : Config) :
    boundaryDeviation μ ω N ≤ horizontalCost N ω +
      (2 * (1 + (localSecondMoment P).toReal) + 2 * B) * N +
      √(columnFluctuationSq P N ω) := by
  apply boundaryDeviation_le
  intro z hz
  simp only [NNReal.coe_natCast] at hz
  have hz0 : |z.1| ≤ (N : ℤ) := by
    have h := hz 0
    change |(z.1 : ℝ)| ≤ (N : ℝ) at h
    exact_mod_cast h
  have hz1 : |z.2| ≤ (N : ℤ) := by
    have h := hz 1
    change |(z.2 : ℝ)| ≤ (N : ℝ) at h
    exact_mod_cast h
  have ht := passageTime_le_coordinateCosts ω hz0 hz1
  have hc := abs_centered_column_le P N ω hz0
  have hm := integral_columnCost_le hP hMoment N z.1
  have hnorm : ‖toPlane z‖ ≤ 2 * N := by
    have h := R413.norm_le_abs_add_abs (toPlane z)
    linarith only [h, hz 0, hz 1]
  have hμ := (hμB (toPlane z)).trans (mul_le_mul_of_nonneg_left hnorm hB)
  have hT0 : 0 ≤ (passageTime ω 0 z : ℝ) := NNReal.coe_nonneg _
  have hμ0 : 0 ≤ μ.val (toPlane z) := apply_nonneg _ _
  have ha := le_abs_self (columnCost N z.1 ω - ∫ η, columnCost N z.1 η ∂P)
  apply abs_le.2
  constructor <;> linarith only [ht, hc, hm, hμ, hT0, hμ0, ha,
    horizontalCost_nonneg N ω, Real.sqrt_nonneg (columnFluctuationSq P N ω)]

theorem sq_three_sum_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem boundaryDeviation_sq_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) {B : ℝ} (hB : 0 ≤ B) (hμB : ∀ x, μ.val x ≤ B * ‖x‖)
    (N : ℕ) (ω : Config) :
    boundaryDeviation μ ω N ^ 2 ≤ 3 * (horizontalCost N ω ^ 2 +
      ((2 * (1 + (localSecondMoment P).toReal) + 2 * B) * N) ^ 2 +
      columnFluctuationSq P N ω) := by
  have hH := horizontalCost_nonneg N ω
  have h := sq_le_sq₀ (boundaryDeviation_nonneg μ ω N)
    (show 0 ≤ horizontalCost N ω +
      (2 * (1 + (localSecondMoment P).toReal) + 2 * B) * N +
      √(columnFluctuationSq P N ω) by
        positivity)
  have hh := h.2 (boundaryDeviation_le_coordinate_bound hP hMoment μ hB hμB N ω)
  exact hh.trans (by simpa only [Real.sq_sqrt (columnFluctuationSq_nonneg P N ω)] using
    (sq_three_sum_le (horizontalCost N ω)
      ((2 * (1 + (localSecondMoment P).toReal) + 2 * B) * N)
      (√(columnFluctuationSq P N ω))))

/-- Uniform quadratic growth of the unnormalized boundary deviation. -/
theorem integral_boundaryDeviation_sq_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) {B : ℝ} (hB : 0 ≤ B) (hμB : ∀ x, μ.val x ≤ B * ‖x‖)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ω => boundaryDeviation μ ω N ^ 2) P ∧
    (∫ ω, boundaryDeviation μ ω N ^ 2 ∂P) ≤
      (138 * (localSecondMoment P).toReal +
        3 * (2 * (1 + (localSecondMoment P).toReal) + 2 * B) ^ 2) * (N : ℝ) ^ 2 := by
  let c := 2 * (1 + (localSecondMoment P).toReal) + 2 * B
  have hH := (memLp_horizontalCost hP hMoment N).integrable_sq
  have hS := integrable_columnFluctuationSq hP hMoment N
  have hi : Integrable (fun ω => 3 * (horizontalCost N ω ^ 2 + (c * N) ^ 2 +
      columnFluctuationSq P N ω)) P := ((hH.add (integrable_const _)).add hS).const_mul 3
  have hD : Integrable (fun ω => boundaryDeviation μ ω N ^ 2) P := by
    apply hi.mono' ((measurable_boundaryDeviation μ N).pow_const 2).aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact boundaryDeviation_sq_le hP hMoment μ hB hμB N ω
  refine ⟨hD, ?_⟩
  calc ∫ ω, boundaryDeviation μ ω N ^ 2 ∂P
      ≤ ∫ ω, 3 * (horizontalCost N ω ^ 2 + (c * N) ^ 2 + columnFluctuationSq P N ω) ∂P :=
        integral_mono hD hi (boundaryDeviation_sq_le hP hMoment μ hB hμB N)
    _ = 3 * ((∫ ω, horizontalCost N ω ^ 2 ∂P) + (c * N) ^ 2 +
        ∫ ω, columnFluctuationSq P N ω ∂P) := by
      rw [integral_const_mul]
      congr 1
      have hHC : Integrable (fun ω => horizontalCost N ω ^ 2 + (c * N) ^ 2) P :=
        hH.add (integrable_const _)
      rw [integral_add hHC hS, integral_add hH (integrable_const ((c * N) ^ 2)),
        integral_const, probReal_univ, one_smul]
    _ ≤ 3 * (4 * (N : ℝ) ^ 2 * (localSecondMoment P).toReal + (c * N) ^ 2 +
        42 * (N : ℝ) ^ 2 * (localSecondMoment P).toReal) := by
      gcongr
      · exact integral_sq_horizontalCost_le hP hMoment N
      · exact integral_columnFluctuationSq_le hP hMoment hN
    _ = _ := by dsimp [c]; ring

/-- The normalized deviations have a uniform second moment. -/
theorem exists_uniform_boundaryDeviation_sq (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (μ : PlaneNorm) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ N : ℕ,
      ∫⁻ ω, ‖boundaryDeviation μ ω N / (N : ℝ)‖ₑ ^ 2 ∂P ≤ K := by
  obtain ⟨B, hB, hμB⟩ := Convex.exists_le_mul_norm μ.val
  let K : ℝ := 138 * (localSecondMoment P).toReal +
    3 * (2 * (1 + (localSecondMoment P).toReal) + 2 * B) ^ 2
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hi, hbound⟩ := integral_boundaryDeviation_sq_le hP hMoment μ hB hμB hN
  have hfi : Integrable (fun ω => (boundaryDeviation μ ω N / (N : ℝ)) ^ 2) P := by
    simp_rw [div_pow]
    exact hi.div_const _
  have hbound' : (∫ ω, (boundaryDeviation μ ω N / (N : ℝ)) ^ 2 ∂P) ≤ K := by
    simp_rw [div_pow]
    rw [integral_div, div_le_iff₀ (sq_pos_of_pos hNr)]
    exact hbound
  have heq : (fun ω => ‖boundaryDeviation μ ω N / (N : ℝ)‖ₑ ^ 2) =
      fun ω => ENNReal.ofReal ((boundaryDeviation μ ω N / (N : ℝ)) ^ 2) := by
    funext ω
    rw [Real.eNorm_eq_ofReal (div_nonneg (boundaryDeviation_nonneg μ ω N) hNr.le),
      ENNReal.ofReal_pow (div_nonneg (boundaryDeviation_nonneg μ ω N) hNr.le)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbound'

end AhlbergHoffman.Strict.BoundaryMean
