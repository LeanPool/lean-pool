/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundVandermonde

/-! # Slater bounded -/

@[expose] public section

open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

private theorem abs_pow_mul_gaussian_le (k : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x ^ k * Real.exp (-a * x ^ 2)| ≤ 1 + (k ! : ℝ) / a ^ k := by
  rw [abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  by_cases h : |x| ≤ 1
  · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    have he : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity))
    exact (mul_le_mul hp he (Real.exp_nonneg _) zero_le_one).trans
      (by simpa only [one_mul] using le_add_of_nonneg_right (show 0 ≤ (k ! : ℝ) / a ^ k
          by positivity))
  · have hx : 1 ≤ |x| := le_of_lt (lt_of_not_ge h)
    have hp : |x| ^ k ≤ (x ^ 2) ^ k := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg x), sq_abs x]
    have hser := Real.pow_div_factorial_le_exp _ (show 0 ≤ a * x ^ 2 by positivity) k
    have hf : 0 < (k ! : ℝ) := by positivity
    have ha' : 0 < a ^ k := by positivity
    rw [div_le_iff₀ hf, mul_pow] at hser
    have hb : (x ^ 2) ^ k ≤ Real.exp (a * x ^ 2) * (k ! : ℝ) / a ^ k := by
      rw [le_div_iff₀ ha']
      rwa [mul_comm ((x ^ 2) ^ k)]
    calc
      _ ≤ (x ^ 2) ^ k * Real.exp (-a * x ^ 2) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ _ * Real.exp (-a * x ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (k ! : ℝ) / a ^ k := by
        rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg]
        field_simp [Real.exp_ne_zero]
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem bounded_transverseOscillator (ω : ℝ) (hω : 0 < ω) (x : ℝ) :
    |transverseOscillatorOrbital ω x| ≤ (ω / Real.pi) ^ (1 / 4 : ℝ) := by
  unfold transverseOscillatorOrbital
  rw [abs_of_nonneg (by positivity)]
  have hle : -ω * x ^ 2 / 2 ≤ 0 := by nlinarith [mul_nonneg hω.le (sq_nonneg x)]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hle)

/-- The exact finite oscillator Slater wavefunction is globally bounded. -/
theorem exists_abs_bound_zeroCouplingWavefunction {N M : ℕ} {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Configuration N M, |zeroCouplingWavefunction ωx ωy q| ≤ B := by
  let a := ωx / 2
  let b := (ωy / Real.pi) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hspecies (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : Fin n → ℝ, |oscillatorSlater ωx ωy x y| ≤ C := by
    let c (j : Fin n) : ℝ := 1 + ((j : ℕ).factorial : ℝ) / a ^ (j : ℕ)
    have hc (j : Fin n) : 0 ≤ c j := by dsimp [c]; positivity
    refine ⟨|oscillatorSlaterConstant ωx n| *
      (∑ _σ : Equiv.Perm (Fin n), ∏ j, c j) * (∏ _i : Fin n, b), by positivity, ?_⟩
    intro x y
    let D := Matrix.diagonal (fun i => Real.exp (-a * (x i) ^ 2))
    have hgauss : Real.exp (-ωx * (∑ i, (x i) ^ 2) / 2) = D.det := by
      rw [Matrix.det_diagonal, ← Real.exp_sum, ← Finset.mul_sum]
      congr 1
      dsimp [a]
      ring
    have hdet : |(D * Matrix.vandermonde x).det| ≤
        ∑ _σ : Equiv.Perm (Fin n), ∏ j, c j := by
      rw [Matrix.det_apply']
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [abs_mul, Finset.abs_prod]
      have hsign : |(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      simp only [D, Matrix.diagonal_mul, Matrix.vandermonde_apply]
      rw [mul_comm]
      exact abs_pow_mul_gaussian_le (j : ℕ) ha (x (σ j))
    unfold oscillatorSlater
    rw [hgauss, mul_assoc (oscillatorSlaterConstant ωx n), ← Matrix.det_mul]
    simp only [abs_mul, Finset.abs_prod]
    have htrans : (∏ i, |transverseOscillatorOrbital ωy (y i)|) ≤ ∏ _i : Fin n, b :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => bounded_transverseOscillator
          ωy hy (y i))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdet (abs_nonneg _)) htrans
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  obtain ⟨CN, hCN, hN⟩ := hspecies N
  obtain ⟨CM, hCM, hM⟩ := hspecies M
  refine ⟨CN * CM, mul_nonneg hCN hCM, fun q => ?_⟩
  rw [zeroCouplingWavefunction, abs_mul]
  exact mul_le_mul (hN _ _) (hM _ _) (abs_nonneg _) hCN

end

end C187.PassB
