/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Frame.Rows
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick

/-!
# Independent retention probabilities

The expectation of the product of the affine Gaussian factors is the
permanent of the matrix obtained by thinning its off-diagonal entries.
-/

public section

namespace Lieb.Frame
open Matrix Finset MeasureTheory
open scoped ComplexOrder ComplexConjugate

variable {n : ℕ} {V A : Mat n} {p q : Fin n → ℝ}

/-- The covariance with its off-diagonal entries thinned by independent coordinate selection. -/
@[expose] noncomputable def thin (A : Mat n) (q : Fin n → ℝ) :=
  Phase.scale A q + diagonal (fun i => (↑(1-q i : ℝ) : ℂ))

/-- The product integrand for the Gaussian representation of the thinned permanent. -/
@[expose] noncomputable def integrand (V : Mat n) (q : Fin n → ℝ) (z : Fin n → ℂ) :=
  ∏ i, (1 - q i + q i * ‖(V *ᵥ z) i‖^2)

theorem thin_diag (hd : ∀ i, A i i = 1) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    thin A q i i = 1 := by
  rw [thin, Matrix.add_apply, Phase.scale, of_apply, diagonal_apply_eq, hd, mul_one,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hq i)]
  push_cast
  ring

theorem thin_psd (V : Mat n) (hq : ∀ i, q i ≤ 1) :
    (thin (V * Vᴴ) q).PosSemidef := by
  rw [thin, ← weighted_gram]
  exact (posSemidef_self_mul_conjTranspose _).add (PosSemidef.diagonal fun i =>
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hq i), rfl⟩)

theorem thin_gram (V : Mat n) (hq : ∀ i, q i ≤ 1) (i j : Fin n) :
    thin (V * Vᴴ) q i j =
      ∑ r, augGram (weighted V q) (Real.sqrt (1-q i)) i r *
        star (augGram (weighted V q) (Real.sqrt (1-q j)) j r) := by
  rw [thin, ← weighted_gram, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  simp only [diagonal_apply, augGram, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst j
    simp only [ite_true, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr (hq i))]
  · simp [h]

theorem thin_inner (V : Mat n) (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) (z : Fin n → ℂ) :
    (∫ ξ, ∏ i, (∑ r, augGram (weighted V q) (Real.sqrt (1-q i)) i r * Sum.elim z ξ r) *
      star (∑ r, augGram (weighted V q) (Real.sqrt (1-q i)) i r * Sum.elim z ξ r)
      ∂stdComplexGaussian (Fin n)) = (integrand V q z : ℂ) := by
  simp_rw [fun i ξ => augGram_apply_elim (weighted V q) (Real.sqrt (1-q i)) i z ξ]
  let w := weighted V q *ᵥ z
  change (∫ ξ, ∏ i, (w i + Real.sqrt (1-q i) * ξ i) * star (w i + Real.sqrt (1-q i) *
    ξ i) ∂stdComplexGaussian (Fin n)) = _
  rw [stdComplexGaussian, integral_fintype_prod_eq_prod (f := fun i x =>
    (w i + Real.sqrt (1-q i) * x) * star (w i + Real.sqrt (1-q i) * x)), integrand,
    Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have h := integral_affine_factor (w i) (Real.sqrt (1-q i)) False False
  simp only [ite_false, not_false_eq_true, and_self, ite_true] at h
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Real.sq_sqrt (sub_nonneg.mpr (hu i))]
  unfold w weighted
  rw [← mulVec_mulVec, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq i),
    add_comm, Complex.ofReal_add]

theorem integral_thin (V : Mat n) (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) :
    Integrable (integrand V q) (stdComplexGaussian (Fin n)) ∧
    ∫ z, integrand V q z ∂stdComplexGaussian (Fin n) = (thin (V * Vᴴ) q).permanent.re := by
  let b := fun i => augGram (weighted V q) (Real.sqrt (1-q i)) i
  obtain ⟨hi,he⟩ := integrable_and_integral_stdComplexGaussian_sum (integrable_wick b b)
  have hm : thin (V * Vᴴ) q = Matrix.of fun i j => ∑ r, b i r * star (b j r) := by
    ext i j : 1
    exact thin_gram V hu i j
  unfold b at hi he
  simp_rw [thin_inner V hq hu] at hi he
  constructor
  · exact hi.re.congr (ae_of_all _ fun z => Complex.ofReal_re _)
  · rw [hm, ← integral_wick]
    unfold b
    rw [he, integral_complex_ofReal, Complex.ofReal_re]

end Lieb.Frame
