/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173SharedCalibration
public import LeanPool.C173.C173StrengthRecovery

/-! The shared words for the coefficient power sums in C173 Eq. (14). -/

@[expose] public section

noncomputable section
open MeasureTheory MvPolynomial C173CollectiveCommutator C173OperatorWords
open scoped BigOperators

namespace C173.SharedCalibration

open C173.ScalarExtractor (force)
open C173.SmallBall (extractedShift)

/-- The calibrated word `G_k` of Eq. (14), with `G_0 = M`. -/
def strengthLinearWord (T : ℝ) : ℕ → ObservablePolynomial
  | 0 => readoutWord
  | k + 1 =>
    (-4 * T)⁻¹ • commWord (commWord generatorWord extractionWord) (strengthLinearWord T k)

/-- The Eq. (14) normalized double commutator extracting the scalar `k`th power sum. -/
def strengthSumWord (T : ℝ) (k : ℕ) : ObservablePolynomial :=
  (-2 * T)⁻¹ • commWord (commWord generatorWord readoutWord) (strengthLinearWord T k)

/-- In each physical model the shared recursion multiplies by `Σ_i a_i^k x_i` for
`a_i = T^3 g_i^2`. The additive calibration shift cancels in the commutator. -/
theorem eval_strengthLinearWord {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) (strengthLinearWord T k) =
      mulOp (weightedReadout fun i ↦ (T ^ 3 * g i ^ 2) ^ k) := by
  induction k with
  | zero =>
    rw [strengthLinearWord, eval_readoutWord]
    simp only [weightedReadout, readout, pow_zero, C_1, one_mul]
  | succ k ih =>
    simp only [strengthLinearWord, map_smul, eval_commWord, eval_generatorWord,
      eval_extractionWord g h K hK T, ih]
    change (-4 * T)⁻¹ • (comm (comm (physicalOp T (force K g h))
      (mulOp (weightedQuadratic (fun i ↦ T ^ 3 * g i ^ 2) + C (extractedShift g K T))))
      (mulOp (weightedReadout fun i ↦ (T ^ 3 * g i ^ 2) ^ k))) = _
    rw [PhysicalWords.physical_quadratic_linear T hT]
    apply congrArg (fun w ↦ mulOp (weightedReadout w))
    funext i
    exact (pow_succ' _ k).symm

/-- The shared observable extracts the literal scalar power sum as a multiple of identity. -/
theorem eval_strengthSumWord {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) (strengthSumWord T k) =
      (∑ i, (T ^ 3 * g i ^ 2) ^ k) • (LinearMap.id : Op (Fin n)) := by
  simp only [strengthSumWord, map_smul, eval_commWord, eval_generatorWord, eval_readoutWord,
    eval_strengthLinearWord g h K hK hT k]
  exact PhysicalWords.physical_strength_sum T hT _ _

/-- The exact Eq. (14) Gibbs expectation is the strength-coefficient power sum. -/
theorem gibbsWordExpectation_strengthSumWord {n : ℕ} (g h : Fin n → ℝ)
    (K : Fin n → Fin n → ℝ) (hK : ∀ i j, K i j = K j i)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    gibbsWordExpectation g h K T (strengthSumWord T k) = ∑ i, (T ^ 3 * g i ^ 2) ^ k := by
  let _ : IsProbabilityMeasure (gibbsMeasure g h K T) :=
    isProbabilityMeasure_gibbsMeasure g h K hg hT
  unfold gibbsWordExpectation
  rw [eval_strengthSumWord g h K hK hT.ne' k]
  simp

/-- The common word expectations give all power sums at the calibrated temperature. -/
theorem strengthPowerSums_of_sharedWordExpectations {n : ℕ}
    (g h g' h' : Fin n → ℝ) (K K' : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i) {T : ℝ} (hT : 0 < T)
    (hWords : ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g' h' K' T w)
    (k : ℕ) : (∑ i, (T ^ 3 * g i ^ 2) ^ k) = ∑ i, (T ^ 3 * g' i ^ 2) ^ k := by
  rw [← gibbsWordExpectation_strengthSumWord g h K hK hg hT k,
    ← gibbsWordExpectation_strengthSumWord g' h' K' hK' hg' hT k]
  exact hWords (strengthSumWord T k)

/-- At the calibrated dimension and temperature, a single coordinate permutation
aligns both arrays of positive quartic strengths, including repeated strengths. -/
theorem strengthAlignment_of_sharedWordExpectations {n : ℕ}
    (g h g' h' : Fin n → ℝ) (K K' : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i) {T : ℝ} (hT : 0 < T)
    (hWords : ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g' h' K' T w) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g' (σ i) = g i := by
  apply exists_strengthPermutation_of_scaledSquarePowerSums hT g g' hg hg'
  intro k
  exact strengthPowerSums_of_sharedWordExpectations g h g' h' K K' hK hK' hg hg' hT hWords (k + 1)

end C173.SharedCalibration
