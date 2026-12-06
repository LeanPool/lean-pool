/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174CircleFactor
public import LeanPool.FiniteRingFermionSupport.C174GramFilters
import Mathlib.Tactic

/-!
# Circle feasibility and normalized Gram feasibility

Nonnegative trigonometric interpolants on the full unit circle and normalized
positive semidefinite Gram matrices give equivalent finite-sample criteria.
-/

@[expose] public section

noncomputable section

namespace C174CircleGram

open Matrix Polynomial C174CircleFactor C174GramFilters
open scoped BigOperators MatrixOrder ComplexOrder

/-- The circle-wide trigonometric feasibility statement in Theorem 1. -/
def CircleFeasible {r N : ℕ} (nodes : Fin N → ℂ) (f : Fin N → ℝ) : Prop :=
  ∃ A B : ℂ → ℝ,
    CircleTrigDegreeLE (r - 1) A ∧ CircleTrigDegreeLE (r - 1) B ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ A z ∧ 0 ≤ B z) ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧ (A z ≠ 0 ∨ B z ≠ 0)) ∧
      ∀ m, (1 - f m) * A (nodes m) = f m * B (nodes m)

private def polynomialRow {r : ℕ} (i : Fin r) (p : ℂ[X]) :
    Matrix (Fin r) (Fin r) ℂ := fun j k => if j = i then p.coeff k else 0

private theorem rate_polynomialRow {r : ℕ} (i : Fin r) (p : ℂ[X])
    (hp : p.natDegree < r) (z : ℂ) :
    filterRate (polynomialRow i p) z = ‖p.eval z‖ ^ 2 := by
  have he (j : Fin r) :
      (polynomialRow i p *ᵥ powerVector r z) j = if j = i then p.eval z else 0 := by
    by_cases h : j = i
    · rw [ite_eq_left h, eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
      simp [polynomialRow, mulVec, dotProduct, powerVector, h]
    · simp [polynomialRow, mulVec, dotProduct, powerVector, h]
  calc
    filterRate (polynomialRow i p) z =
        ∑ j : Fin r, if j = i then ‖p.eval z‖ ^ 2 else 0 := by
      unfold filterRate
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [he, h]
    _ = _ := by simp

private def rowPolynomial {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) : ℂ[X] :=
  ∑ j : Fin r, C (W i j) * X ^ (j : ℕ)

private theorem degree_rowPolynomial {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    (rowPolynomial W i).natDegree ≤ r - 1 := by
  unfold rowPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  have hj := j.isLt
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem eval_rowPolynomial {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ)
    (i : Fin r) (z : ℂ) :
    (rowPolynomial W i).eval z = (W *ᵥ powerVector r z) i := by
  simp [rowPolynomial, eval_finsetSum, mulVec, dotProduct, powerVector]

theorem circleTrigDegreeLE_filterRate {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) :
    CircleTrigDegreeLE (r - 1) (filterRate W) := by
  have h : filterRate W = fun z => ∑ i : Fin r, ‖(rowPolynomial W i).eval z‖ ^ 2 := by
    funext z
    unfold filterRate
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_rowPolynomial]
  rw [h]
  exact CircleTrigDegreeLE.sum _ Finset.univ _ (fun i _ =>
    circleTrigDegreeLE_sq_norm _ _ (degree_rowPolynomial W i))

private theorem filterRate_nonnegative {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    0 ≤ filterRate W z := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mass_nonnegative {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) :
    0 ≤ coefficientMass W := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem eq_zero_of_mass_zero {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ)
    (hW : coefficientMass W = 0) : W = 0 := by
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hW j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg ‖W i j‖)).mp hj i (Finset.mem_univ i)
  simpa only [Matrix.zero_apply] using
    (norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hi)) : W i j = 0)

private def scaleMatrix {r : ℕ} (c : ℂ) (W : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j => c * W i j

private theorem mass_scale {r : ℕ} (c : ℂ) (W : Matrix (Fin r) (Fin r) ℂ) :
    coefficientMass (scaleMatrix c W) = ‖c‖ ^ 2 * coefficientMass W := by
  simp only [coefficientMass, scaleMatrix, norm_mul, mul_pow, Finset.mul_sum]

private theorem rate_scale {r : ℕ} (c : ℂ) (W : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    filterRate (scaleMatrix c W) z = ‖c‖ ^ 2 * filterRate W z := by
  have he (i : Fin r) :
      (scaleMatrix c W *ᵥ powerVector r z) i = c * (W *ᵥ powerVector r z) i := by
    simp [scaleMatrix, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  simp only [filterRate, he, norm_mul, mul_pow, Finset.mul_sum]

/-- Items 2 and 3 of the printed C174 theorem. Both directions use the
full circle and no symmetry assumption is made on the node data. -/
theorem circle_feasible_iff_normalized_gram {r N : ℕ} (hr : 0 < r) (hSize : r ≤ N)
    (nodes : Fin N → ℂ) (hDistinct : Function.Injective nodes)
    (hNodes : ∀ m, ‖nodes m‖ = 1) (f : Fin N → ℝ) (hf : ∀ m, f m < 1) :
    CircleFeasible (r := r) nodes f ↔
      ∃ A B : Matrix (Fin r) (Fin r) ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        A.trace + B.trace = 1 ∧
        ∀ m, gramRate A (nodes m) = (f m / (1 - f m)) * gramRate B (nodes m) := by
  rw [gram_feasibility_iff_filters nodes f hf]
  constructor
  · rintro ⟨A, B, hA, hB, hPos, ⟨z, hz, hNZ⟩, hBalance⟩
    obtain ⟨p, hp, hpa⟩ := circle_nonnegative_polynomial_factor (r - 1) A hA
      (fun z hz => (hPos z hz).1)
    obtain ⟨q, hq, hqb⟩ := circle_nonnegative_polynomial_factor (r - 1) B hB
      (fun z hz => (hPos z hz).2)
    let i : Fin r := ⟨0, hr⟩
    let U := polynomialRow i p
    let V := polynomialRow i q
    have hu (w : ℂ) (hw : ‖w‖ = 1) : filterRate U w = A w :=
      (rate_polynomialRow i p (by omega) w).trans (hpa w hw).symm
    have hv (w : ℂ) (hw : ‖w‖ = 1) : filterRate V w = B w :=
      (rate_polynomialRow i q (by omega) w).trans (hqb w hw).symm
    let mass := coefficientMass U + coefficientMass V
    have hm : 0 < mass := by
      by_contra! hn
      have hu0 := eq_zero_of_mass_zero U
        (le_antisymm (by dsimp [mass] at hn; linarith [mass_nonnegative V]) (mass_nonnegative U))
      have hv0 := eq_zero_of_mass_zero V
        (le_antisymm (by dsimp [mass] at hn; linarith [mass_nonnegative U]) (mass_nonnegative V))
      have hza := hu z hz
      have hzb := hv z hz
      rw [hu0] at hza
      rw [hv0] at hzb
      have ha0 : A z = 0 := by simpa [filterRate] using hza.symm
      have hb0 : B z = 0 := by simpa [filterRate] using hzb.symm
      exact (hNZ.resolve_left (fun hne => hne ha0)) hb0
    let c : ℂ := (↑(Real.sqrt mass) : ℂ)⁻¹
    have hc : ‖c‖ ^ 2 * mass = 1 := by
      dsimp only [c]
      rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
    refine ⟨scaleMatrix c U, scaleMatrix c V, ?_, fun m => ?_⟩
    · rwa [mass_scale, mass_scale, ← mul_add]
    · rw [rate_scale, rate_scale, hu _ (hNodes m), hv _ (hNodes m)]
      calc
        _ = ‖c‖ ^ 2 * ((1 - f m) * A (nodes m)) := by ring
        _ = ‖c‖ ^ 2 * (f m * B (nodes m)) := by rw [hBalance m]
        _ = _ := by ring
  · rintro ⟨U, V, hMass, hBalance⟩
    refine ⟨filterRate U, filterRate V, circleTrigDegreeLE_filterRate U,
      circleTrigDegreeLE_filterRate V,
      (fun z _ => ⟨filterRate_nonnegative U z, filterRate_nonnegative V z⟩), ?_, hBalance⟩
    obtain ⟨m, hm⟩ := exists_positive_sample nodes hDistinct hSize U V hMass
    exact ⟨nodes m, hNodes m, hm.imp ne_of_gt ne_of_gt⟩

end C174CircleGram

end

end
