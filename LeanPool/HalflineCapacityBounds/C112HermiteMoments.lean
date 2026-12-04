/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteOrthonormal
import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The full-line version of the triangular Hermite moment argument from the
DRE10 odd-half-line completeness proof. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite

private lemma oscillator_coeff_of_lt {n k : ℕ} (hnk : n < k) :
    (oscillatorPolynomial 1 n).coeff k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnk
  clear hnk
  induction n generalizing k with
  | zero => simp only [oscillatorPolynomial_zero]; exact coeff_C
  | succ n ih =>
    rw [oscillatorPolynomial_coeff_succ_succ, add_right_comm,
      show n + k + 1 + 2 = n + (k + 2) + 1 by omega, ih k, ih (k + 2)]
    ring

private lemma oscillator_coeff_self (n : ℕ) :
    (oscillatorPolynomial 1 n).coeff n = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oscillatorPolynomial_coeff_succ_succ, ih,
      oscillator_coeff_of_lt (by omega), mul_zero, sub_zero, pow_succ]
    ring

private lemma oscillator_natDegree (n : ℕ) :
    (oscillatorPolynomial 1 n).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  apply degree_eq_of_le_of_coeff_ne_zero
  · simp_rw [degree_le_iff_coeff_zero, Nat.cast_lt]
    exact fun m hm => oscillator_coeff_of_lt hm
  · rw [oscillator_coeff_self]
    exact pow_ne_zero _ (by norm_num)

private def gaussianPair (F : Wave) (p : Polynomial ℝ) : ℂ :=
  ∫ x, F x * (polynomialGaussian 1 p x : ℂ)

private lemma gaussianPair_integrable (F : Wave) (p : Polynomial ℝ) :
    Integrable (fun x => F x * (polynomialGaussian 1 p x : ℂ)) volume := by
  have hr := polynomialGaussian_memLp (show (0 : ℝ) < 1 by norm_num) p
  have hp : MemLp (fun x => (polynomialGaussian 1 p x : ℂ)) 2 volume :=
    hr.of_le
      (Complex.continuous_ofReal.comp (polynomialGaussian_continuous 1 p)).aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Complex.norm_real]))
  exact (Lp.memLp F).integrable_mul hp

private lemma gaussianPair_add (F : Wave) (p q : Polynomial ℝ) :
    gaussianPair F (p + q) = gaussianPair F p + gaussianPair F q := by
  unfold gaussianPair
  rw [← integral_add (gaussianPair_integrable F p) (gaussianPair_integrable F q)]
  congr 1
  funext x
  simp only [polynomialGaussian, eval_add, Complex.ofReal_mul, Complex.ofReal_add]
  ring

private lemma gaussianPair_smul (F : Wave) (c : ℝ) (p : Polynomial ℝ) :
    gaussianPair F (c • p) = (c : ℂ) * gaussianPair F p := by
  unfold gaussianPair
  rw [← integral_const_mul]
  congr 1
  funext x
  simp [polynomialGaussian, Polynomial.eval_smul, mul_comm, mul_assoc]

private lemma gaussianPair_sum (F : Wave) (s : Finset ℕ) (p : ℕ → Polynomial ℝ) :
    gaussianPair F (∑ k ∈ s, p k) = ∑ k ∈ s, gaussianPair F (p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianPair, polynomialGaussian]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, gaussianPair_add, ih]

private lemma gaussianPair_of_inner (F : Wave) (n : ℕ) :
    gaussianPair F (oscillatorPolynomial 1 n) =
      (normFactor n : ℂ) * ⟪orbital n, F⟫_ℂ := by
  unfold gaussianPair
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [orbital_coe_ae n] with x hx
  rw [hx]
  have hpos : 0 < normFactor n := by unfold normFactor; positivity
  have hscale : (normFactor n : ℂ) * (mode n x : ℂ) = (raw n x : ℂ) := by
    have hr : normFactor n * mode n x = raw n x := by
      rw [mode, mul_comm, div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hr
  change F x * (raw n x : ℂ) = _
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  rw [← hscale]
  ring

private lemma orthogonal_gaussianPair_moments (F : Wave)
    (h : ∀ n, ⟪orbital n, F⟫_ℂ = 0) (j : ℕ) :
    gaussianPair F (X ^ j) = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he : gaussianPair F (oscillatorPolynomial 1 j) = 0 := by
      rw [gaussianPair_of_inner, h, mul_zero]
    have hp := (oscillatorPolynomial 1 j).as_sum_range_C_mul_X_pow
    rw [oscillator_natDegree] at hp
    rw [hp, gaussianPair_sum, Finset.sum_range_succ] at he
    have hs : ∑ k ∈ Finset.range j,
        gaussianPair F (C ((oscillatorPolynomial 1 j).coeff k) * X ^ k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [← smul_eq_C_mul, gaussianPair_smul, ih k (Finset.mem_range.mp hk), mul_zero]
    rw [hs, zero_add, ← smul_eq_C_mul, gaussianPair_smul, oscillator_coeff_self] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)))

/-- Multiplication by the oscillator Gaussian yields an integrable density
whose polynomial moments vanish for an orbital orthogonal to every mode. -/
def dampedOrbital (F : Wave) (x : ℝ) : ℂ :=
  F x * (Real.exp (-x ^ 2 / 2) : ℂ)

theorem dampedOrbital_moments (F : Wave) (h : ∀ n, ⟪orbital n, F⟫_ℂ = 0) :
    ∀ n : ℕ, (∫ x, dampedOrbital F x * (x : ℂ) ^ n) = 0 := by
  intro n
  have hpair := orthogonal_gaussianPair_moments F h n
  unfold gaussianPair at hpair
  convert hpair using 1
  congr 1
  funext x
  simp only [dampedOrbital, polynomialGaussian, eval_pow, eval_X, Complex.ofReal_mul,
    Complex.ofReal_pow, one_mul, neg_mul]
  ring

end C112.Hermite
