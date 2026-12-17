/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Mean
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Density

/-! # Averaging translated integrals over the phase -/

public section
namespace Lieb.Shift
open MeasureTheory Real Matrix Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

/-- The average of the translated integrand and its Gaussian density multiplier over a full
rotation. -/
@[expose] noncomputable def average (w : ι → ℂ) (F : (ι → ℂ) → ℝ) (z : ι → ℂ) :=
  ∫ t, change (phase t • w) z * F (z + phase t • w) ∂arc

theorem average_integral (w : ι → ℂ) {F : (ι → ℂ) → ℝ} (hf : Continuous F)
    (hp : ∀ z, 0 ≤ F z) (hi : Integrable F (stdComplexGaussian ι)) :
    Integrable (average w F) (stdComplexGaussian ι) ∧
    (∫ z, average w F z ∂stdComplexGaussian ι) = 2*π * ∫ z, F z ∂stdComplexGaussian ι := by
  let f := fun (t : ℝ) (z : ι → ℂ) => change (phase t • w) z * F (z + phase t • w)
  have ht (t : ℝ) := translate (phase t • w) hf.measurable hi
  have hnorm (t : ℝ) : (∫ z, ‖f t z‖ ∂stdComplexGaussian ι) = ∫ z, F z ∂stdComplexGaussian ι := by
    refine Eq.trans ?_ (ht t).2
    apply integral_congr_ae
    exact ae_of_all _ fun z => Real.norm_of_nonneg
      (mul_nonneg (prod_nonneg fun _ _ => (exp_pos _).le) (hp _))
  have hc : Continuous (Function.uncurry f) := by
    have : Continuous phase := continuous_circleMap _ _
    unfold Function.uncurry f change
    fun_prop
  have h : Integrable (Function.uncurry f) (arc.prod (stdComplexGaussian ι)) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (ht t).1, ?_⟩
    exact (integrable_const _).congr (ae_of_all _ fun t => (hnorm t).symm)
  refine ⟨h.integral_prod_right, (integral_integral_swap h).symm.trans ?_⟩
  refine Eq.trans ?_ (arc_const _)
  exact integral_congr_ae (ae_of_all _ fun t => (ht t).2)

theorem expand_norm (x y : ℂ) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*(conj x*y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem change_eq (w z : ι → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    change (u • w) z = exp (-Phase.energy w) *
      ‖Complex.exp (-(star z ⬝ᵥ w) * u)‖ ^ 2 := by
  rw [change, ← Real.exp_sum, Complex.norm_exp, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Phase.energy, dotProduct, Pi.star_apply, Complex.star_def,
    neg_mul, sum_mul, Complex.neg_re, Complex.re_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [expand_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hu, one_mul,
    show conj (z i) * (u*w i) = conj (z i)*w i*u by ring]
  ring

theorem mean_lower {F : (ι → ℂ) → ℝ} (hf : Continuous F) (w z : ι → ℂ)
    (f : ℂ → ℂ) (hfd : Differentiable ℂ f) (hz : f 0 = 1)
    {P : ℝ} (hp : 0 ≤ P)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → P * ‖f u‖^2 ≤ F (z + u • w)) :
    2*π * (exp (-Phase.energy w) * P) ≤ average w F z := by
  let g := fun u : ℂ => Complex.exp (-(star z ⬝ᵥ w) * u) * f u
  have hd : Differentiable ℂ g := by unfold g; fun_prop
  have h₀ : g 0 = 1 := by simp [g,hz]
  let A := exp (-Phase.energy w) * P
  have hb := mul_le_mul_of_nonneg_left (mean g hd h₀) (show 0 ≤ A by unfold A; positivity)
  rw [mul_comm (2*π), average]
  refine hb.trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((phase_int _ (hd.continuous.norm.pow 2)).const_mul A)
    (phase_int (fun u => change (u • w) z * F (z + u • w)) (by unfold change; fun_prop)) ?_
  intro t
  dsimp only [A,g]
  rw [change_eq _ _ (phase_norm t), norm_mul, mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hl _ (phase_norm t))
    (by positivity))

end Lieb.Shift
