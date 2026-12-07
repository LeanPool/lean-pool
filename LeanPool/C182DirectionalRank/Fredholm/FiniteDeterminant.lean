/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.OrderedGram
public import LeanPool.C182DirectionalRank.Fredholm.PrincipalMinorCount
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite-rank Fredholm identity with the actual feature Gram. No spectral,
invariance, positivity or probability premises are required. -/

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped ComplexConjugate BigOperators
namespace C182Fredholm
variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- The real part of the order-`n` correlation determinant, integrated and divided by `n!`. -/
def coefficient (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : ℝ :=
  (∫ p : Fin n → X, (corr K p).re ∂Measure.pi (fun _ => μ)) / n.factorial

/-- The determinant of `I + X • G` as a polynomial in `X`. -/
def detPolynomial (G : Matrix J J ℂ) := Matrix.det (1 + (Polynomial.X : ℂ[X]) • G.map C)

theorem finite_gram_coefficient (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℂ)
    (hφ : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) μ) (n : ℕ) :
    coefficient μ (kernel φ) n = ((detPolynomial (gramMatrix μ φ)).coeff n).re := by
  obtain ⟨hi,h⟩ := integrated_ordered_gram μ φ hφ n
  rw [ordered_minors_eq_det_coeff] at h
  unfold coefficient
  have hre : (∫ p : Fin n → X, (corr (kernel φ) p).re ∂Measure.pi (fun _ => μ)) =
      (∫ p : Fin n → X, corr (kernel φ) p ∂Measure.pi (fun _ => μ)).re := integral_re hi
  rw [hre, h]
  simp [Complex.mul_re, detPolynomial, Nat.factorial_ne_zero]

omit [MeasurableSpace X] in
theorem detPolynomial_eval (G : Matrix J J ℂ) (z : ℂ) :
    (detPolynomial G).eval z = (1 + z • G).det := by
  unfold detPolynomial
  change (evalRingHom z) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.smul_apply, hij] <;> ring

omit [MeasurableSpace X] in
theorem finite_det_hasSum (G : Matrix J J ℂ) :
    HasSum (fun n => (-1 : ℝ)^n * ((detPolynomial G).coeff n).re) ((1-G).det.re) := by
  let p := detPolynomial G
  have h : HasSum (fun n => (p.coeff n) * (-1 : ℂ)^n) (p.eval (-1)) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
  have he : p.eval (-1) = (1-G).det := by simp [p, detPolynomial_eval, sub_eq_add_neg]
  rw [he] at h
  have h' := Complex.hasSum_re h
  convert h' using 1
  funext n
  rw [show (-1 : ℂ)^n = (((-1 : ℝ)^n : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_comm _ _

/-- Alternating factorial-minor integrals sum to the determinant of I−Gram,
not an assumed spectral generating function. -/
theorem finite_kernel_hole (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℂ)
    (hφ : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) μ) :
    HasSum (fun n => (-1 : ℝ)^n * coefficient μ (kernel φ) n) ((1 - gramMatrix μ φ).det.re) := by
  simpa only [finite_gram_coefficient μ φ hφ] using finite_det_hasSum (gramMatrix μ φ)

end C182Fredholm
