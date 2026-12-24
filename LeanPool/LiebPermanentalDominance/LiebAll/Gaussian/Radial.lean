/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # A radial test for squared norms of holomorphic polynomials -/

public section
namespace Lieb.Gaussian
open MeasureTheory Finset Set Polynomial
open scoped ComplexConjugate

variable {g : ℝ → ℝ}

/-- Measurability and weighted integrability conditions for all Gaussian radial moments. -/
structure Radial (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  integ (n : ℕ) : Integrable (fun z : ℂ => ‖z‖ ^ n * g (‖z‖^2)) stdComplexGaussianOne
  mass (k : ℕ) : 0 ≤ ∫ z : ℂ, ‖z‖ ^ (2*k) * g (‖z‖^2) ∂stdComplexGaussianOne

theorem orthogonal (g : ℝ → ℝ) {a b : ℕ} (h : a ≠ b) :
    ∫ z, z^a * conj z^b * (g (‖z‖^2) : ℂ) ∂stdComplexGaussianOne = 0 := by
  rw [integral_stdComplexGaussianOne_polar]
  have hset : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 * Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) •
          (Complex.polarCoord.symm p ^ a * conj (Complex.polarCoord.symm p) ^ b *
            (g (‖Complex.polarCoord.symm p‖^2) : ℂ)) =
        ((p.1 ^ (a + b + 1) * Real.exp (-p.1 ^ 2) * Real.pi⁻¹ * g (p.1^2) : ℝ) : ℂ) *
          Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * p.2) := fun p hp => by
    rw [polarCoord_symm_pow_mul_conj_pow, Complex.real_smul,
      Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1)]
    push_cast
    ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hset,
    setIntegral_prod_mul
      (fun r : ℝ => ((r ^ (a + b + 1) * Real.exp (-r ^ 2) * Real.pi⁻¹ * g (r^2) : ℝ) : ℂ))
      (fun θ : ℝ => Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * Complex.I * θ)),
    integral_Ioo_cexp_int_mul, ite_eq_right (by omega), mul_zero]

/-- One term in the expansion of a squared polynomial norm with radial weight. -/
@[expose] noncomputable def monom (g : ℝ → ℝ) (p : ℂ[X]) (i j : ℕ) (z : ℂ) :=
  (p.coeff i * conj (p.coeff j)) * (z^i * conj z^j * (g (‖z‖^2) : ℂ))

theorem Radial.integrable_monom (hg : Radial g) (p : ℂ[X]) (i j : ℕ) :
    Integrable (monom g p i j) stdComplexGaussianOne := by
  apply Integrable.const_mul
  have hm := hg.meas
  refine (hg.integ (i + j)).mono (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun z => ?_)
  simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_add, le_refl]

theorem Radial.monom_nonneg (hg : Radial g) (p : ℂ[X]) (i j : ℕ) :
    0 ≤ (∫ z, monom g p i j z ∂stdComplexGaussianOne).re := by
  unfold monom
  rw [integral_const_mul]
  by_cases h : i = j
  · subst j
    have he (z : ℂ) : z^i * conj z^i * (g (‖z‖^2) : ℂ) =
        ((‖z‖ ^ (2*i) * g (‖z‖^2) : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast
      rfl
    simp_rw [he]
    rw [integral_complex_ofReal, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (hg.mass _)
  · rw [orthogonal g h, mul_zero, Complex.zero_re]

theorem monom_sum (g : ℝ → ℝ) (p : ℂ[X]) (z : ℂ) :
    ((‖p.eval z‖^2 * g (‖z‖^2) : ℝ) : ℂ) =
      ∑ i ∈ range (p.natDegree+1), ∑ j ∈ range (p.natDegree+1), monom g p i j z := by
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, eval_eq_sum_range,
    map_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, monom]
  ring

theorem Radial.polynomial (hg : Radial g) (p : ℂ[X]) :
    Integrable (fun z => ‖p.eval z‖^2 * g (‖z‖^2)) stdComplexGaussianOne ∧
      0 ≤ ∫ z, ‖p.eval z‖^2 * g (‖z‖^2) ∂stdComplexGaussianOne := by
  let s := range (p.natDegree+1)
  have h (i : ℕ) := integrable_finsetSum s (fun j _ => hg.integrable_monom p i j)
  constructor
  · exact (integrable_finsetSum s (fun i _ => h i)).re.congr (ae_of_all _ fun z => by
      exact congrArg Complex.re (monom_sum g p z).symm)
  · rw [← Complex.ofReal_re (∫ z, ‖p.eval z‖^2 * g (‖z‖^2) ∂stdComplexGaussianOne),
      ← integral_complex_ofReal]
    simp_rw [monom_sum]
    rw [integral_finsetSum _ (fun i _ => h i), Complex.re_sum]
    apply sum_nonneg
    intro i _
    rw [integral_finsetSum _ (fun j _ => hg.integrable_monom p i j), Complex.re_sum]
    exact sum_nonneg fun j _ => hg.monom_nonneg p i j

end Lieb.Gaussian
