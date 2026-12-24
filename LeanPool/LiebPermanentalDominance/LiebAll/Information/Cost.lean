/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Integral
public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Gamma

/-! # Lower bounds on the diagonal part of the permanent Hessian -/

public section
namespace Lieb.Information
open Matrix Finset MeasureTheory Gaussian
open scoped ComplexOrder

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {t m v : ℝ}

/-- Scales the factor matrix by the square root of the interpolation parameter. -/
@[expose] noncomputable def scaled (t : ℝ) (V : Matrix (Fin n) κ ℂ) :=
  (Real.sqrt t : ℂ) • V

omit [DecidableEq κ] in
theorem scaled_factor (ht : 0 < t) (V : Matrix (Fin n) κ ℂ) (z : κ → ℂ) (i : Fin n) :
    ‖(scaled t V *ᵥ z) i‖^2 + (1-t) = factor t (‖V i ⬝ᵥ z‖^2) := by
  rw [scaled, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le, factor]
  rw [add_comm]
  rfl

omit [DecidableEq κ] in
theorem scaled_model (ht : 0 < t) (V : Matrix (Fin n) κ ℂ) :
    Model (1-t) (scaled t V) (pathMat (V * Vᴴ) t) := by
  intro i j
  have hs : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = t := by
    exact_mod_cast Real.mul_self_sqrt ht.le
  rw [pathMat_apply, add_comm, Matrix.mul_apply, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [scaled, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, conjTranspose_apply]
  rw [← hs]
  ring

variable {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {V : Matrix (Fin (n + 1)) κ ℂ}

/-- The reciprocal-squared row contribution after clearing the common weight product. -/
@[expose] noncomputable def term (c : ℝ) (η : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :=
  weight c η / (‖η j‖^2+c)^2

theorem term_eq {c : ℝ} (hc : 0 < c) (η : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    term c η j = weight c (η ∘ j.succAbove) / (‖η j‖^2+c) := by
  rw [term, weight_split η j]
  field_simp

omit [DecidableEq κ] in
theorem Model.term_int {c : ℝ} (h : Model c V D) (hc : 0 < c) (j : Fin (n + 1)) :
    Integrable (fun z => term c (V *ᵥ z) j) (stdComplexGaussian κ) := by
  refine (((h.drop j).weigh hc).1.div_const c).mono' ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold term weight mulVec dotProduct
    fun_prop
  rw [term_eq hc, Real.norm_of_nonneg (div_nonneg (weight_nonneg hc _) (by positivity))]
  exact div_le_div_of_nonneg_left (weight_nonneg hc _) hc (le_add_of_nonneg_left (sq_nonneg _))

omit [DecidableEq κ] in
theorem Model.term_lower (h : Model (1 - t) (scaled t V) D)
    (ht : 0 < t) (hu : t < 1) (hv : ∀ i, V i ⬝ᵥ star (V i) = 1)
    (hg : Radial (test t m v)) (j : Fin (n + 1)) :
    (m+v) * (delMat j D).permanent.re - v * D.permanent.re ≤
      ∫ z, term (1-t) (scaled t V *ᵥ z) j ∂stdComplexGaussian κ := by
  classical
  let b := scaled t V
  have hc := sub_pos.mpr hu
  obtain ⟨hw,ew⟩ := h.weigh hc
  obtain ⟨hr,er⟩ := (h.drop j).weigh hc
  have hi := h.term_int hc j
  have he (z : κ → ℂ) :
      (∏ i : Fin n, ((1-t) + t*‖V (j.succAbove i) ⬝ᵥ z‖^2)) * test t m v (‖V j ⬝ᵥ z‖^2) =
      term (1-t) (b *ᵥ z) j + v * weight (1-t) (b *ᵥ z) -
        (m+v) * weight (1-t) (erase b j *ᵥ z) := by
    have hp : (∏ i : Fin n, ((1-t) + t*‖V (j.succAbove i) ⬝ᵥ z‖^2)) =
        weight (1-t) (erase b j *ᵥ z) :=
      prod_congr rfl fun i _ => (scaled_factor ht V z (j.succAbove i)).symm
    rw [hp, term_eq hc, weight_split (b *ᵥ z) j, erase_apply, test, ← scaled_factor ht V z j]
    unfold b
    ring
  have hm := hg.tilt univ (fun i => V (j.succAbove i)) (fun _ => hc.le) (fun _ => ht.le)
    (hv j)
  simp only [he] at hm
  have ht' := hi.add (hw.const_mul v)
  specialize hm (ht'.sub (hr.const_mul (m+v)))
  simp only [Pi.add_def] at ht'
  rw [integral_sub ht' (hr.const_mul _), integral_add hi (hw.const_mul _), integral_const_mul,
    integral_const_mul, ew, er] at hm
  linarith

end Lieb.Information
