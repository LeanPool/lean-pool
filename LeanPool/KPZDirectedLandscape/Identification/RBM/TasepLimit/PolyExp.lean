/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Polynomials against exponentials on half-lines

`e^{cx} |q(x)|` is integrable on `(−∞, a]` for every polynomial `q` and `c > 0`
(`integrableOn_exp_mul_abs_eval_Iic`), and integrability on `rbmGapMeasure a` reduces to
integrability of the sections on `(−∞, a_i]` (`integrable_rbmGapMeasure_of_sections`).
-/

public section

open MeasureTheory Polynomial Set
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

theorem rbm_abs_pow_le_exp {c : ℝ} (hc : 0 < c) (i : ℕ) (x : ℝ) :
    |x| ^ i ≤ (i.factorial : ℝ) * (2 / c) ^ i *
      (Real.exp (c / 2 * x) + Real.exp (-(c / 2) * x)) := by
  have hs : 0 ≤ c / 2 * |x| := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hs i
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp (c / 2 * |x|) ≤ Real.exp (c / 2 * x) + Real.exp (-(c / 2) * x) := by
    rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩
    · rw [hx]
      linarith [Real.exp_pos (-(c / 2) * x)]
    · rw [hx, show c / 2 * -x = -(c / 2) * x by ring]
      linarith [Real.exp_pos (c / 2 * x)]
  have h3 : |x| ^ i = (2 / c) ^ i * (c / 2 * |x|) ^ i := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h3]
  calc (2 / c) ^ i * (c / 2 * |x|) ^ i
      ≤ (2 / c) ^ i * (Real.exp (c / 2 * |x|) * i.factorial) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (2 / c) ^ i * ((Real.exp (c / 2 * x) + Real.exp (-(c / 2) * x)) * i.factorial) := by
        gcongr
    _ = _ := by ring

theorem rbm_abs_eval_le (q : ℝ[X]) (x : ℝ) :
    |q.eval x| ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * |x| ^ i := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul, abs_pow]

/-- `e^{cx} |q(x)|`, `c > 0`, is integrable on every half-line `(−∞, a]`. -/
theorem integrableOn_exp_mul_abs_eval_Iic {c : ℝ} (hc : 0 < c) (q : ℝ[X]) (a : ℝ) :
    IntegrableOn (fun x => Real.exp (c * x) * |q.eval x|) (Iic a) := by
  set K : ℝ := ∑ i ∈ Finset.range (q.natDegree + 1),
    |q.coeff i| * ((i.factorial : ℝ) * (2 / c) ^ i)
  have hg : IntegrableOn (fun x => K * (Real.exp ((3 * c / 2) * x) + Real.exp ((c / 2) * x)))
      (Iic a) :=
    ((integrableOn_exp_mul_Iic (by positivity) a).add
      (integrableOn_exp_mul_Iic (by positivity) a)).const_mul K
  refine hg.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (q.continuous.abs)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hE : Real.exp (c * x) * (Real.exp (c / 2 * x) + Real.exp (-(c / 2) * x)) =
      Real.exp ((3 * c / 2) * x) + Real.exp ((c / 2) * x) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc Real.exp (c * x) * |q.eval x|
      ≤ Real.exp (c * x) * ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * |x| ^ i :=
        mul_le_mul_of_nonneg_left (rbm_abs_eval_le q x) (Real.exp_pos _).le
    _ ≤ Real.exp (c * x) * ∑ i ∈ Finset.range (q.natDegree + 1),
          |q.coeff i| * ((i.factorial : ℝ) * (2 / c) ^ i *
            (Real.exp (c / 2 * x) + Real.exp (-(c / 2) * x))) := by
        gcongr with i _
        exact rbm_abs_pow_le_exp hc i x
    _ = K * (Real.exp ((3 * c / 2) * x) + Real.exp ((c / 2) * x)) := by
        rw [← hE, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem measurableSet_rbmGapDomain {m : ℕ} (a : Fin m → ℝ) :
    MeasurableSet {z : Fin m × ℝ | z.2 ≤ a z.1} :=
  measurableSet_le measurable_snd ((Measurable.of_discrete : Measurable a).comp measurable_fst)

/-- Integrability on `rbmGapMeasure a` from integrability of the sections on `(−∞, a_i]`. -/
theorem integrable_rbmGapMeasure_of_sections {m : ℕ} (a : Fin m → ℝ) {f : Fin m × ℝ → ℝ}
    (hf : Measurable f) (hi : ∀ i, IntegrableOn (fun x => f (i, x)) (Iic (a i))) :
    Integrable f (rbmGapMeasure a) := by
  change IntegrableOn f {z : Fin m × ℝ | z.2 ≤ a z.1} (Measure.count.prod volume)
  rw [← integrable_indicator_iff (measurableSet_rbmGapDomain a)]
  apply (integrable_prod_iff
    (hf.indicator (measurableSet_rbmGapDomain a)).aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun i => ?_, Integrable.of_finite⟩
  have he : (fun x => {z : Fin m × ℝ | z.2 ≤ a z.1}.indicator f (i, x)) =
      (Iic (a i)).indicator (fun x => f (i, x)) := by
    funext x
    by_cases hx : x ≤ a i <;>
      simp only [Set.indicator, mem_ofPred_eq, mem_Iic, hx, ite_true, ite_false]
  rw [he, integrable_indicator_iff measurableSet_Iic]
  exact hi i

end KPZIdentification.RBM.TasepLimit

end
