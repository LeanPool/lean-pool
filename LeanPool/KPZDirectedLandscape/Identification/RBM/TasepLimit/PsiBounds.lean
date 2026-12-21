/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Exponentially weighted bounds for the modes `Ψ^n_k`

For `c ≥ 1` the weighted modes `e^{−cx} |Ψ^n_k(x)|` are controlled on half-lines `(−∞, a]`:
the positive modes are polynomials times a Gaussian, and `e^{−cx}` only shifts the Gaussian
(`rbm_exp_mul_rbmHeat_sub`); the negative modes `∂^{−r} e^{t∂²/2} δ_d` satisfy
`0 ≤ Ψ(x) ≤ e^{cx} e^{c²t/2 − cd}` because `∂^{−r}(x, y) ≤ e^{c(x − y)}`.
These are the bounds behind the exponential-weight conjugation of the PK4 memo (§2.1).
-/

public section

open MeasureTheory Polynomial Set Real
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZIdentification.RBM.Formula

theorem rbmHeat_nonneg (t x : ℝ) : 0 ≤ rbmHeat t x := by
  unfold rbmHeat
  positivity

/-- Completing the square: `e^{−cx} p_t(x − d) = e^{c²t/2 − cd} p_t(x − (d − ct))`. -/
theorem rbm_exp_mul_rbmHeat_sub {t : ℝ} (ht : 0 < t) (c d x : ℝ) :
    Real.exp (-c * x) * rbmHeat t (x - d) =
      Real.exp (c ^ 2 * t / 2 - c * d) * rbmHeat t (x - (d - c * t)) := by
  unfold rbmHeat
  rw [mul_div_assoc', mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem integrable_exp_mul_rbmHeat_sub {t : ℝ} (ht : 0 < t) (c d : ℝ) :
    Integrable (fun x => Real.exp (-c * x) * rbmHeat t (x - d)) := by
  simp_rw [rbm_exp_mul_rbmHeat_sub ht c d]
  have := integrable_eval_mul_rbmHeat_sub ht (d - c * t) (C (Real.exp (c ^ 2 * t / 2 - c * d)))
  simpa only [eval_C] using this

theorem integral_exp_mul_rbmHeat_sub {t : ℝ} (ht : 0 < t) (c d : ℝ) :
    ∫ x, Real.exp (-c * x) * rbmHeat t (x - d) = Real.exp (c ^ 2 * t / 2 - c * d) := by
  simp_rw [rbm_exp_mul_rbmHeat_sub ht c d]
  rw [integral_const_mul, integral_rbmHeat_sub ht, mul_one]

/-- Positive modes: `e^{−cx} |P(x) p_t(x − d)|` is integrable on the line. -/
theorem integrable_exp_mul_abs_eval_mul_rbmHeat {t : ℝ} (ht : 0 < t) (c d : ℝ) (P : ℝ[X]) :
    Integrable (fun x => Real.exp (-c * x) * |P.eval x * rbmHeat t (x - d)|) := by
  have h := (integrable_eval_mul_rbmHeat_sub ht (d - c * t)
    (C (Real.exp (c ^ 2 * t / 2 - c * d)) * P)).abs
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_C]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (rbmHeat_nonneg _ _),
    abs_of_nonneg (rbmHeat_nonneg _ _), abs_of_pos (Real.exp_pos _),
    show Real.exp (-c * x) * (|P.eval x| * rbmHeat t (x - d)) =
      |P.eval x| * (Real.exp (-c * x) * rbmHeat t (x - d)) by ring,
    rbm_exp_mul_rbmHeat_sub ht c d x]
  ring

/-- Positive modes against polynomials: `|P(x) p_t(x − d)| |q(x)|` is integrable on the line. -/
theorem integrable_abs_eval_mul_rbmHeat_mul_abs {t : ℝ} (ht : 0 < t) (d : ℝ) (P q : ℝ[X]) :
    Integrable (fun x => |P.eval x * rbmHeat t (x - d)| * |q.eval x|) := by
  refine (integrable_eval_mul_rbmHeat_sub ht d (P * q)).abs.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_mul, abs_mul]
  ring

theorem rbmInvDeriv_nonneg (r : ℕ) (x y : ℝ) : 0 ≤ rbmInvDeriv r x y := by
  unfold rbmInvDeriv
  split_ifs with h
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr h.le) _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem rbmInvDeriv_le_exp {c : ℝ} (hc : 1 ≤ c) (r : ℕ) (x y : ℝ) :
    rbmInvDeriv r x y ≤ Real.exp (c * (x - y)) := by
  unfold rbmInvDeriv
  split_ifs with h
  · have hs : 0 ≤ x - y := sub_nonneg.mpr h.le
    refine (Real.pow_div_factorial_le_exp _ hs _).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  · exact (Real.exp_pos _).le

theorem measurable_rbmInvDeriv (r : ℕ) :
    Measurable (fun z : ℝ × ℝ => rbmInvDeriv r z.1 z.2) := by
  unfold rbmInvDeriv
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  exact ((measurable_fst.sub measurable_snd).pow_const _).div_const _

theorem integrable_rbmInvDeriv_mul_rbmHeat {t : ℝ} (ht : 0 < t) (r : ℕ) (d x : ℝ) :
    Integrable (fun y => rbmInvDeriv r x y * rbmHeat t (y - d)) := by
  have hg : Integrable (fun y => Real.exp x * (Real.exp (-1 * y) * rbmHeat t (y - d))) :=
    (integrable_exp_mul_rbmHeat_sub ht 1 d).const_mul _
  refine hg.mono' (((measurable_rbmInvDeriv r).comp (measurable_const.prodMk measurable_id)).mul
    ?_).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  · unfold rbmHeat
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rbmInvDeriv_nonneg _ _ _)
      (rbmHeat_nonneg _ _)), ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (rbmHeat_nonneg _ _)
    have := rbmInvDeriv_le_exp le_rfl r x y
    rw [one_mul] at this
    convert this using 2
    ring

/-- Negative modes: `0 ≤ ∂^{−r} e^{t∂²/2} δ_d (x) ≤ e^{cx} e^{c²t/2 − cd}` for `c ≥ 1`. -/
theorem rbm_negMode_bound {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 1 ≤ c) (r : ℕ) (d x : ℝ) :
    0 ≤ ∫ y, rbmInvDeriv r x y * rbmHeat t (y - d) ∧
      Real.exp (-c * x) * ∫ y, rbmInvDeriv r x y * rbmHeat t (y - d) ≤
        Real.exp (c ^ 2 * t / 2 - c * d) := by
  refine ⟨integral_nonneg fun y => mul_nonneg (rbmInvDeriv_nonneg _ _ _) (rbmHeat_nonneg _ _), ?_⟩
  have hle : ∫ y, rbmInvDeriv r x y * rbmHeat t (y - d) ≤
      ∫ y, Real.exp (c * x) * (Real.exp (-c * y) * rbmHeat t (y - d)) := by
    refine integral_mono (integrable_rbmInvDeriv_mul_rbmHeat ht r d x)
      ((integrable_exp_mul_rbmHeat_sub ht c d).const_mul _) fun y => ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (rbmHeat_nonneg _ _)
    convert rbmInvDeriv_le_exp hc r x y using 2
    ring
  rw [integral_const_mul, integral_exp_mul_rbmHeat_sub ht c d] at hle
  calc Real.exp (-c * x) * ∫ y, rbmInvDeriv r x y * rbmHeat t (y - d)
      ≤ Real.exp (-c * x) * (Real.exp (c * x) * Real.exp (c ^ 2 * t / 2 - c * d)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (c ^ 2 * t / 2 - c * d) := by
        rw [← mul_assoc, ← Real.exp_add, show -c * x + c * x = 0 by ring, Real.exp_zero, one_mul]

theorem rbmPsiInt_of_nonneg {X0 : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (n : ℕ) {k : ℤ} (hk : 0 ≤ k)
    (x : ℝ) :
    rbmPsiInt X0 t n k x = (rbmHeatDerivPoly t (X0 (n - k.toNat)) k.toNat).eval x *
      rbmHeat t (x - X0 (n - k.toNat)) := by
  simp only [rbmPsiInt, hk, ite_true, rbmPsi, iteratedDeriv_rbmHeat_sub ht]

theorem rbmPsiInt_of_neg (X0 : ℕ → ℝ) (t : ℝ) (n : ℕ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    rbmPsiInt X0 t n k x =
      ∫ y, rbmInvDeriv (-k).toNat x y * rbmHeat t (y - X0 (n + (-k).toNat)) := by
  simp only [rbmPsiInt, not_le.mpr hk, ite_false]

theorem measurable_rbmPsiInt (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) (k : ℤ) :
    Measurable (rbmPsiInt X0 t n k) := by
  by_cases hk : 0 ≤ k
  · simp_rw [funext (rbmPsiInt_of_nonneg (X0 := X0) ht n hk)]
    refine (Polynomial.continuous _).measurable.mul ?_
    unfold rbmHeat
    fun_prop
  · simp_rw [funext (rbmPsiInt_of_neg X0 t n (not_le.mp hk))]
    have hm : StronglyMeasurable (Function.uncurry fun x y =>
        rbmInvDeriv (-k).toNat x y * rbmHeat t (y - X0 (n + (-k).toNat))) := by
      refine ((measurable_rbmInvDeriv _).mul ?_).stronglyMeasurable
      unfold rbmHeat
      fun_prop
    exact (hm.integral_prod_right' (ν := volume)).measurable

end KPZIdentification.RBM.TasepLimit

end
