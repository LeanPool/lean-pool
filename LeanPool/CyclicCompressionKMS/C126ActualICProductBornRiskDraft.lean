/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteICReconstructionDraft
public import LeanPool.CyclicCompressionKMS.C126FiniteProductRiskDraft

/-!
# Finite informationally complete measurement and product Born risk

The result specializes the measurement and reconstruction to the same
explicit effects. For positive dimension and sample size and a density
input, it derives the POVM, statistical law, and reconstruction risk.
Empirical reconstruction is used only as an estimator.
-/

@[expose] public section

noncomputable section
namespace C126ActualICProductBornRiskDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousLawPhysicalStates
open C126HaarChoiCoreDraft C126FiniteICMeasurementDraft
open C126FiniteICGlobalDraft C126FiniteICReconstructionDraft
open C126FiniteProductRiskDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- A type adapter, with no new measurement or effect. -/
def rawEffect (d : ℕ) (y : Outcome d) : Mat (Fin d) :=
  Matrix.of.symm (effect d y)

theorem rawEffect_matrix (d : ℕ) (y : Outcome d) :
    Matrix.of (rawEffect d y) = effect d y := rfl

theorem rawEffect_posSemidef {d : ℕ} (hd : 0 < d) (y : Outcome d) :
    (Matrix.of (rawEffect d y)).PosSemidef := effect_posSemidef hd y

theorem rawEffect_complete {d : ℕ} (hd : 0 < d) :
    (∑ y : Outcome d, rawEffect d y) = rawOne (Fin d) := by
  apply Matrix.of.injective
  rw [matrix_rawOne]
  change (∑ y : Outcome d, effect d y) = (1 : Matrix (Fin d) (Fin d) ℂ)
  exact effect_complete hd

theorem born_eq_probability {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    born (rawEffect d) (Matrix.of.symm X) = probability X := rfl

/-- Literal recursive tensor-product POVM in the accepted Basis convention.
At N=0 its Hilbert space and its outcome space are both PUnit. -/
def productPOVM (d N : ℕ) (z : Basis (Outcome d) N) :
    Matrix (Basis (Fin d) N) (Basis (Fin d) N) ℂ :=
  Matrix.of (productEffect (rawEffect d) N z)

theorem productPOVM_posSemidef {d : ℕ} (hd : 0 < d) (N : ℕ)
    (z : Basis (Outcome d) N) : (productPOVM d N z).PosSemidef :=
  productEffect_posSemidef (rawEffect d) (rawEffect_posSemidef hd) N z

theorem productPOVM_complete {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑ z : Basis (Outcome d) N, productPOVM d N z) = 1 := by
  have h := productEffect_complete (rawEffect d) (rawEffect_complete hd) N
  calc
    (∑ z : Basis (Outcome d) N, productPOVM d N z) =
        Matrix.of (∑ z : Basis (Outcome d) N, productEffect (rawEffect d) N z) := by
      ext i j
      simp only [productPOVM, Matrix.sum_apply, Matrix.of_apply, Finset.sum_apply]
    _ = Matrix.of (rawOne (Basis (Fin d) N)) := congrArg Matrix.of h
    _ = 1 := by rw [matrix_rawOne]

theorem product_input_density {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.PosSemidef) (htr : Matrix.trace X = 1) (N : ℕ) :
    (Matrix.of (power (Matrix.of.symm X) N)).PosSemidef ∧
      Matrix.trace (Matrix.of (power (Matrix.of.symm X) N)) = 1 := by
  exact power_density (Matrix.of.symm X) ⟨hX,htr⟩ N

/-- This is explicitly Re Tr(E_z X^tensorN), with Matrix multiplication.
The iid formula is proved below and is not this definition. -/
def bornWeight {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (N : ℕ) (z : Basis (Outcome d) N) : ℝ :=
  (Matrix.trace (productPOVM d N z *
    Matrix.of (power (Matrix.of.symm X) N))).re

/-- Actual complex trace factorization, inherited from the four-index
tensor trace identity and induction. No statistical law is supplied. -/
theorem product_trace_eq_iid {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (N : ℕ) (z : Basis (Outcome d) N) :
    Matrix.trace (productPOVM d N z * Matrix.of (power (Matrix.of.symm X) N)) =
      (iid (probability X) N z : ℂ) := by
  have h := born_product (rawEffect d) (Matrix.of.symm X)
    (rawEffect_posSemidef hd) hX N z
  simpa only [productPOVM, born_eq_probability, pair_eq_trace] using h

theorem bornWeight_eq_iid {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (N : ℕ) (z : Basis (Outcome d) N) :
    bornWeight X N z = iid (probability X) N z := by
  have h := congrArg Complex.re (product_trace_eq_iid hd X hX N z)
  simpa only [bornWeight, Complex.ofReal_re] using h

theorem bornWeight_nonneg {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (N : ℕ) (z : Basis (Outcome d) N) : 0 ≤ bornWeight X N z := by
  rw [bornWeight_eq_iid hd X hX]
  exact iid_nonneg (probability X) (probability_nonneg hd X hX) N z

theorem bornWeight_sum {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (htr : Matrix.trace X = 1) (N : ℕ) :
    (∑ z : Basis (Outcome d) N, bornWeight X N z) = 1 := by
  simp_rw [bornWeight_eq_iid hd X hX]
  exact iid_sum (probability X) (probability_sum hd X htr) N

theorem bornWeight_one {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (y : Outcome d) :
    bornWeight X 1 (y,PUnit.unit) = probability X y := by
  have h := bornWeight_eq_iid hd X hX 1 (y,PUnit.unit)
  exact h.trans (mul_one _)

/-- Actual one-copy quantum indicator first and second moments. All
probabilities, including zero, use precisely the trace-defined weight. -/
theorem actual_indicator_moments {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (a : Outcome d) :
    (∑ y : Outcome d, bornWeight X 1 (y,PUnit.unit) * indicator a y) = probability X a ∧
    (∑ y : Outcome d, bornWeight X 1 (y,PUnit.unit) * indicator a y ^ 2) = probability X a := by
  simp_rw [bornWeight_one hd X hX]
  exact ⟨indicator_mean (probability X) a, indicator_second (probability X) a⟩

/-- The actual N-copy first/second count moments, for all N including 0.
The recursive product proof accounts for the distinct-copy cross term. -/
theorem actual_count_moments {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (htr : Matrix.trace X = 1) (a : Outcome d) (N : ℕ) :
    (∑ z : Basis (Outcome d) N, bornWeight X N z * count a N z) =
      (N : ℝ) * probability X a ∧
    (∑ z : Basis (Outcome d) N, bornWeight X N z * count a N z ^ 2) =
      (N : ℝ) * probability X a * (1-probability X a) +
        ((N : ℝ) * probability X a) ^ 2 := by
  simp_rw [bornWeight_eq_iid hd X hX]
  exact ⟨count_mean (probability X) (probability_sum hd X htr) a N,
    count_second (probability X) (probability_sum hd X htr) a N⟩

theorem actual_frequency_variance {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (htr : Matrix.trace X = 1) (a : Outcome d) {N : ℕ} (hN : 0 < N) :
    (∑ z : Basis (Outcome d) N,
      bornWeight X N z * (frequency a N z-probability X a)^2) =
        probability X a * (1-probability X a) / N := by
  simp_rw [bornWeight_eq_iid hd X hX]
  exact frequency_variance (probability X) (probability_sum hd X htr) a hN

theorem actual_frequency_abs_bound {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (htr : Matrix.trace X = 1) (a : Outcome d) {N : ℕ} (hN : 0 < N) :
    (∑ z : Basis (Outcome d) N,
      bornWeight X N z * |frequency a N z-probability X a|) ≤
        1 / (2 * Real.sqrt (N : ℝ)) := by
  simp_rw [bornWeight_eq_iid hd X hX]
  exact frequency_abs_bound (probability X) (probability_nonneg hd X hX)
    (probability_sum hd X htr) a hN

/-- Uniform ordered-entry l1 risk of the ACTUAL Born experiment.
The real trace of the same literal product effect appears in the statement.
The dimension constant contains neither X nor any positive-probability bound. -/
theorem actual_reconstruction_risk {d : ℕ} (hd : 0 < d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (htr : Matrix.trace X = 1) {N : ℕ} (hN : 0 < N) :
    (∑ z : Basis (Outcome d) N,
      (Matrix.trace (productPOVM d N z * Matrix.of (power (Matrix.of.symm X) N))).re *
        (∑ i : Fin d, ∑ j : Fin d,
          ‖reconstruct (fun a => frequency a N z) i j-X i j‖)) ≤
      (d : ℝ) * (2*(d : ℝ)-1)^2 / (2 * Real.sqrt (N : ℝ)) := by
  change (∑ z : Basis (Outcome d) N, bornWeight X N z *
    (∑ i : Fin d, ∑ j : Fin d,
      ‖reconstruct (fun a => frequency a N z) i j-X i j‖)) ≤ _
  calc
    (∑ z : Basis (Outcome d) N, bornWeight X N z *
        (∑ i : Fin d, ∑ j : Fin d,
          ‖reconstruct (fun a => frequency a N z) i j-X i j‖)) ≤
      ∑ z : Basis (Outcome d) N, bornWeight X N z *
        (c d * ∑ a : Outcome d, |frequency a N z-probability X a|) := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_left
        (reconstruction_error hd X hX.isHermitian (fun a => frequency a N z))
        (bornWeight_nonneg hd X hX N z)
    _ = c d * ∑ z : Basis (Outcome d) N, ∑ a : Outcome d,
        bornWeight X N z * |frequency a N z-probability X a| := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      calc
        bornWeight X N z * (c d * ∑ a : Outcome d,
            |frequency a N z-probability X a|) =
          c d * (bornWeight X N z * ∑ a : Outcome d,
            |frequency a N z-probability X a|) := by ring
        _ = c d * ∑ a : Outcome d,
            bornWeight X N z * |frequency a N z-probability X a| := by
          rw [Finset.mul_sum]
    _ = c d * ∑ a : Outcome d, ∑ z : Basis (Outcome d) N,
        bornWeight X N z * |frequency a N z-probability X a| := by
      rw [Finset.sum_comm]
    _ ≤ c d * ∑ _a : Outcome d, (1 / (2 * Real.sqrt (N : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (c_pos hd).le
      apply Finset.sum_le_sum
      intro a _
      exact actual_frequency_abs_bound hd X hX htr a hN
    _ = (d : ℝ) * (2*(d : ℝ)-1)^2 / (2 * Real.sqrt (N : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [outcome_card_real hd]
      unfold c
      ring

/-- Finite quantum measurement and tomography. The only
inputs are d,N>=1 and a genuine PSD trace-one X. Measurement physicality
holds for EVERY n including 0. Born factorization, normalized statistical
weights, exact IC reconstruction, moments, and concrete risk are conclusions. -/
theorem actual_product_born_uniform_ic_risk {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (htr : Matrix.trace X = 1) :
    Fintype.card (Outcome d) = d*(2*d-1) ∧
    (∀ n : ℕ,
      (∀ z : Basis (Outcome d) n, (productPOVM d n z).PosSemidef) ∧
      (∑ z : Basis (Outcome d) n, productPOVM d n z) = 1) ∧
    (∀ n : ℕ,
      (Matrix.of (power (Matrix.of.symm X) n)).PosSemidef ∧
      Matrix.trace (Matrix.of (power (Matrix.of.symm X) n)) = 1) ∧
    (∀ n : ℕ, ∀ z : Basis (Outcome d) n,
      Matrix.trace (productPOVM d n z * Matrix.of (power (Matrix.of.symm X) n)) =
        (iid (probability X) n z : ℂ)) ∧
    (∀ n : ℕ,
      (∀ z : Basis (Outcome d) n, 0 ≤ bornWeight X n z) ∧
      (∑ z : Basis (Outcome d) n, bornWeight X n z) = 1) ∧
    reconstruct (probability X) = X ∧
    (∀ a : Outcome d,
      (∑ z : Basis (Outcome d) N,
        bornWeight X N z * (frequency a N z-probability X a)^2) =
          probability X a * (1-probability X a) / N ∧
      (∑ z : Basis (Outcome d) N,
        bornWeight X N z * |frequency a N z-probability X a|) ≤
          1 / (2 * Real.sqrt (N : ℝ))) ∧
    (∑ z : Basis (Outcome d) N,
      (Matrix.trace (productPOVM d N z * Matrix.of (power (Matrix.of.symm X) N))).re *
        (∑ i : Fin d, ∑ j : Fin d,
          ‖reconstruct (fun a => frequency a N z) i j-X i j‖)) ≤
      (d : ℝ) * (2*(d : ℝ)-1)^2 / (2 * Real.sqrt (N : ℝ)) := by
  refine ⟨outcome_card hd, ?_, ?_, ?_, ?_,
    reconstruct_probability hd X hX.isHermitian, ?_,
    actual_reconstruction_risk hd X hX htr hN⟩
  · intro n
    exact ⟨productPOVM_posSemidef hd n, productPOVM_complete hd n⟩
  · exact product_input_density X hX htr
  · exact product_trace_eq_iid hd X hX
  · intro n
    exact ⟨bornWeight_nonneg hd X hX n, bornWeight_sum hd X hX htr n⟩
  · intro a
    exact ⟨actual_frequency_variance hd X hX htr a hN,
      actual_frequency_abs_bound hd X hX htr a hN⟩

end C126ActualICProductBornRiskDraft
