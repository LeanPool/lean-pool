/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Pair
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Principal

/-! # Gaussian formulas for deleting either or both of two rows -/

public section

namespace Lieb.Deletion

open MeasureTheory Matrix

variable {ι : Type} [Fintype ι] {n : ℕ} {t : ℝ}

/-- The interpolation factor between one and the squared complex norm. -/
@[expose] noncomputable def factor (t : ℝ) (x : ℂ) := 1 - t + t * ‖x‖^2

/-- The assertion that the integrand is integrable under the standard product Gaussian and has the
specified expectation. -/
@[expose] def Expect (f : (ι → ℂ) → ℝ) (x : ℝ) :=
  Integrable f (stdComplexGaussian ι) ∧ (∫ z, f z ∂stdComplexGaussian ι) = x

theorem Expect.congr {f g : (ι → ℂ) → ℝ} {x : ℝ} (h : Expect f x) (he : ∀ z, f z = g z) :
    Expect g x := funext he ▸ h

theorem Expect.add {f g : (ι → ℂ) → ℝ} {x y : ℝ} (h : Expect f x) (hg : Expect g y) :
    Expect (fun z => f z + g z) (x+y) :=
  ⟨h.1.add hg.1, by rw [integral_add h.1 hg.1, h.2, hg.2]⟩

theorem Expect.mul {f : (ι → ℂ) → ℝ} {x : ℝ} (h : Expect f x) (a : ℝ) :
    Expect (fun z => a * f z) (a*x) :=
  ⟨h.1.const_mul a, by rw [integral_const_mul, h.2]⟩

theorem path_expect (ht : 0 ≤ t) (ht' : t ≤ 1) {A : Frame.Mat n} (V : Fin n → ι → ℂ)
    (hA : ∀ i j, A i j = V i ⬝ᵥ star (V j)) :
    Expect (fun z => ∏ i, factor t (V i ⬝ᵥ z)) (pathMat A t).permanent.re := by
  classical
  let b := fun i => (Real.sqrt t : ℂ) • V i
  have hD (i j : Fin n) : pathMat A t i j =
      (∑ r, b i r * star (b j r)) + if i = j then ((1-t : ℝ) : ℂ) else 0 := by
    change pathMat A t i j = b i ⬝ᵥ star (b j) + _
    rw [pathMat_apply, hA, add_comm]
    simp only [b, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt ht]
  have he (z : ι → ℂ) (i : Fin n) :
      ‖∑ r, b i r * z r‖^2 + (1-t) = factor t (V i ⬝ᵥ z) := by
    change ‖((Real.sqrt t : ℂ) • V i) ⬝ᵥ z‖^2 + (1-t) = _
    rw [smul_dotProduct, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt ht, factor, add_comm]
  obtain ⟨hi,hv⟩ := integrable_and_integral_prod_normSq_add b (sub_nonneg.mpr ht') hD
  simp_rw [he] at hi hv
  refine ⟨hi.re.congr (ae_of_all _ fun _ => Complex.ofReal_re _), ?_⟩
  rw [hv, integral_complex_ofReal, Complex.ofReal_re]

theorem products (f : Fin (n + 2) → ℝ) (hf : ∀ i, 0 < f i)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    let W := ∏ k, f (i.succAbove (j.succAbove k))
    let r := i.succAbove j
    (∏ k, f k) = f i * (f r * W) ∧
      (∏ k, f (i.succAbove k)) = f r * W ∧
      (∏ k, f (r.succAbove k)) = f i * W := by
  intro W r
  have h : (∏ k, f (i.succAbove k)) = f r * W :=
    Fin.prod_univ_succAbove (fun k => f (i.succAbove k)) j
  have he : (∏ k, f k) = f i * (f r * W) := by
    rw [Fin.prod_univ_succAbove f i, h]
  refine ⟨he, h, mul_left_cancel₀ (hf r).ne' ?_⟩
  rw [← Fin.prod_univ_succAbove f r, he, mul_left_comm]

end Lieb.Deletion
