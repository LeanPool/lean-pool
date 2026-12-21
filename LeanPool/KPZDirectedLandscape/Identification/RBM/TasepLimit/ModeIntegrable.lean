/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PsiBounds
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.PolyExp
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of the weighted modes on half-lines

For `c ≥ 1`, the weighted mode `e^{−cx} |Ψ^n_k(x)|` is integrable on `(−∞, a]` against `e^{Mx}`
(`M > 0`) and against `e^{cx} |q(x)|` (`q` a polynomial). These are the diagonal products of the
envelope of the conjugated biorthogonal kernel.
-/

public section

open MeasureTheory Polynomial Set Real
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZIdentification.RBM.Formula

theorem integrableOn_rbmPsiInt_mul_exp (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 1 ≤ c)
    (n : ℕ) (k : ℤ) {M : ℝ} (hM : 0 < M) (a : ℝ) :
    IntegrableOn (fun x => Real.exp (-c * x) * |rbmPsiInt X0 t n k x| * Real.exp (M * x))
      (Iic a) := by
  have hmeas : AEStronglyMeasurable
      (fun x => Real.exp (-c * x) * |rbmPsiInt X0 t n k x| * Real.exp (M * x))
      (volume.restrict (Iic a)) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (continuous_abs.measurable.comp (measurable_rbmPsiInt X0 ht n k))).mul
      (Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).measurable).aestronglyMeasurable
  by_cases hk : 0 ≤ k
  · set d := X0 (n - k.toNat)
    set P := rbmHeatDerivPoly t d k.toNat
    have hg : IntegrableOn (fun x => Real.exp (M * a) *
        (Real.exp (-c * x) * |P.eval x * rbmHeat t (x - d)|)) (Iic a) :=
      ((integrable_exp_mul_abs_eval_mul_rbmHeat ht c d P).const_mul _).integrableOn
    refine hg.mono' hmeas ((ae_restrict_iff' measurableSet_Iic).2
      (Filter.Eventually.of_forall fun x hx => ?_))
    rw [rbmPsiInt_of_nonneg ht n hk x, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_comm (Real.exp (M * a))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_Iic.mp hx) hM.le)) (by positivity)
  · have hk' : k < 0 := not_le.mp hk
    set d := X0 (n + (-k).toNat)
    have hg : IntegrableOn (fun x => Real.exp (c ^ 2 * t / 2 - c * d) * Real.exp (M * x))
        (Iic a) :=
      (integrableOn_exp_mul_Iic hM a).const_mul _
    refine hg.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    have hb := rbm_negMode_bound ht hc (-k).toNat d x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rbmPsiInt_of_neg X0 t n hk' x,
      abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le

theorem integrableOn_rbmPsiInt_mul_poly (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 1 ≤ c)
    (n : ℕ) (k : ℤ) (q : ℝ[X]) (a : ℝ) :
    IntegrableOn (fun x => Real.exp (-c * x) * |rbmPsiInt X0 t n k x| *
      (Real.exp (c * x) * |q.eval x|)) (Iic a) := by
  have hcancel (x : ℝ) : Real.exp (-c * x) * |rbmPsiInt X0 t n k x| *
      (Real.exp (c * x) * |q.eval x|) = |rbmPsiInt X0 t n k x| * |q.eval x| := by
    rw [show Real.exp (-c * x) * |rbmPsiInt X0 t n k x| * (Real.exp (c * x) * |q.eval x|) =
      (Real.exp (-c * x) * Real.exp (c * x)) * (|rbmPsiInt X0 t n k x| * |q.eval x|) by ring,
      ← Real.exp_add, show -c * x + c * x = 0 by ring, Real.exp_zero, one_mul]
  simp_rw [hcancel]
  have hmeas : AEStronglyMeasurable (fun x => |rbmPsiInt X0 t n k x| * |q.eval x|)
      (volume.restrict (Iic a)) :=
    ((continuous_abs.measurable.comp (measurable_rbmPsiInt X0 ht n k)).mul
      (continuous_abs.comp q.continuous).measurable).aestronglyMeasurable
  by_cases hk : 0 ≤ k
  · refine (integrable_abs_eval_mul_rbmHeat_mul_abs ht (X0 (n - k.toNat))
      (rbmHeatDerivPoly t (X0 (n - k.toNat)) k.toNat) q).integrableOn.congr_fun
      (fun x _ => ?_) measurableSet_Iic
    rw [rbmPsiInt_of_nonneg ht n hk x]
  · have hk' : k < 0 := not_le.mp hk
    set d := X0 (n + (-k).toNat)
    have hg : IntegrableOn (fun x => Real.exp (c ^ 2 * t / 2 - c * d) *
        (Real.exp (c * x) * |q.eval x|)) (Iic a) :=
      (integrableOn_exp_mul_abs_eval_Iic (by linarith) q a).const_mul _
    refine hg.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    have hb := rbm_negMode_bound ht hc (-k).toNat d x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rbmPsiInt_of_neg X0 t n hk' x,
      abs_of_nonneg hb.1]
    have h2 : (∫ y, rbmInvDeriv (-k).toNat x y * rbmHeat t (y - d)) ≤
        Real.exp (c ^ 2 * t / 2 - c * d) * Real.exp (c * x) := by
      have := mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos (c * x)).le
      rwa [← mul_assoc, ← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero,
        one_mul, mul_comm] at this
    calc (∫ y, rbmInvDeriv (-k).toNat x y * rbmHeat t (y - d)) * |q.eval x|
        ≤ Real.exp (c ^ 2 * t / 2 - c * d) * Real.exp (c * x) * |q.eval x| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = _ := by ring

end KPZIdentification.RBM.TasepLimit

end
