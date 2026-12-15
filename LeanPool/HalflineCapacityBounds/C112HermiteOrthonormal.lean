/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteSign
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Polynomial
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite

private lemma raw_mem (n : ℕ) : MemLp (raw n) 2 volume :=
  polynomialGaussian_memLp (show (0 : ℝ) < 1 by norm_num) _

private lemma raw_dmem (n : ℕ) : MemLp (deriv (raw n)) 2 volume :=
  polynomialGaussian_deriv_memLp (show (0 : ℝ) < 1 by norm_num) _

private lemma raw_ddmem (n : ℕ) : MemLp (deriv (deriv (raw n))) 2 volume := by
  unfold raw
  rw [deriv_polynomialGaussian]
  exact polynomialGaussian_deriv_memLp (show (0 : ℝ) < 1 by norm_num) _

private lemma raw_full_ibp (n m : ℕ) :
    (∫ x, raw n x * deriv (deriv (raw m)) x) =
      -(∫ x, deriv (raw n) x * deriv (raw m) x) := by
  have hq : deriv (raw m) = polynomialGaussian 1
      (gaussianDerivativePolynomial 1 (oscillatorPolynomial 1 m)) :=
    deriv_polynomialGaussian _ _
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := raw n) (v := deriv (raw m)) (u' := deriv (raw n)) (v' := deriv (deriv (raw m)))
    (fun x _ => (hasDerivAt_polynomialGaussian 1 (oscillatorPolynomial 1 n)
      x).differentiableAt.hasDerivAt)
    (fun x _ => by rw [hq]; exact (hasDerivAt_polynomialGaussian 1 _ x).differentiableAt.hasDerivAt)
    ((raw_mem n).integrable_mul (raw_ddmem m))
    ((raw_dmem n).integrable_mul (raw_dmem m))
    ((raw_mem n).integrable_mul (raw_dmem m))

private lemma raw_ode (n : ℕ) (x : ℝ) :
    -deriv (deriv (raw n)) x + x ^ 2 * raw n x = (2 * (n : ℝ) + 1) * raw n x := by
  simpa [raw] using polynomialGaussian_oscillator_ode (show (1 : ℝ) ≠ 0 by norm_num) n x

theorem raw_orthogonal {n m : ℕ} (h : n ≠ m) :
    (∫ x, raw n x * raw m x) = 0 := by
  have hW :
      (∫ x, raw n x * deriv (deriv (raw m)) x - raw m x * deriv (deriv (raw n)) x) =
        ∫ x, (2 * ((n : ℝ) - (m : ℝ))) * (raw n x * raw m x) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    linear_combination - (raw n x) * raw_ode m x + raw m x * raw_ode n x
  change (∫ x, (raw n * deriv (deriv (raw m))) x - (raw m * deriv (deriv (raw n))) x) =
    _ at hW
  rw [integral_sub ((raw_mem n).integrable_mul (raw_ddmem m))
    ((raw_mem m).integrable_mul (raw_ddmem n))] at hW
  simp only [Pi.mul_apply] at hW
  rw [raw_full_ibp n m, raw_full_ibp m n, integral_const_mul] at hW
  have hd : (∫ x, deriv (raw m) x * deriv (raw n) x) =
      ∫ x, deriv (raw n) x * deriv (raw m) x := by simp only [mul_comm]
  rw [hd, sub_self] at hW
  have hn : (n : ℝ) ≠ m := by exact_mod_cast h
  exact (mul_eq_zero.mp hW.symm).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))

theorem mode_orthogonal {n m : ℕ} (h : n ≠ m) :
    (∫ x, mode n x * mode m x) = 0 := by
  simp_rw [mode, div_eq_mul_inv]
  have hfactor : (fun x => raw n x * (normFactor n)⁻¹ * (raw m x * (normFactor m)⁻¹)) =
      fun x => ((normFactor n)⁻¹ * (normFactor m)⁻¹) * (raw n x * raw m x) := by
    funext x
    ring
  rw [hfactor, integral_const_mul, raw_orthogonal h, mul_zero]

theorem orbital_coe_ae (n : ℕ) : orbital n =ᵐ[volume] fun x => (mode n x : ℂ) := by
  unfold orbital
  apply MemLp.coeFn_toLp

private lemma orbital_inner (n m : ℕ) :
    ⟪orbital n, orbital m⟫_ℂ = ((∫ x, mode n x * mode m x : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [orbital_coe_ae n, orbital_coe_ae m] with x hn hm
  rw [hn, hm]
  simp [RCLike.inner_apply, mul_comm]

/-- The actual normalized full-line Hermite functions are orthonormal. -/
theorem actualHermite_orthonormal : Orthonormal ℂ orbital := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [orbital_inner]
  by_cases h : n = m
  · subst m
    simp only [ite_true]
    have hp := mode_normalized n
    simp only [pow_two] at hp
    rw [hp]
    norm_num
  · simp [h, mode_orthogonal h]

end C112.Hermite
