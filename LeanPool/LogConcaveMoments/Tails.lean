/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Convex.FunctionTopology
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import LeanPool.LogConcaveMoments.Defs

/-! Integrable log-concave functions have exponential tails. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

lemma right_tail (hf : IsLogConcave f) (hi : Integrable f) :
    ∃ c > 0, IntegrableOn (fun x => exp (c * x) * f x) (Ioi 0) := by
  by_cases hz : ∀ x > 0, f x = 0
  · refine ⟨1, one_pos, ?_⟩
    refine (integrableOn_congr_fun (g := fun _ => (0 : ℝ)) (fun x hx => ?_) measurableSet_Ioi).2
      integrableOn_zero
    simp [hz x hx]
  push Not at hz
  obtain ⟨x0, hx0, hfx0⟩ := hz
  have f0 : 0 < f x0 := lt_of_le_of_ne (hf.nonneg _) (Ne.symm hfx0)
  obtain ⟨x1, hx1, hlt⟩ : ∃ x1 > x0, f x1 < f x0 := by
    by_contra hc
    push Not at hc
    have : IntegrableOn (fun _ : ℝ => f x0) (Ioi x0) := by
      refine Integrable.mono' hi.integrableOn (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      rw [norm_of_nonneg f0.le]; exact hc x hx
    rw [integrableOn_const_iff] at this
    simp [f0.ne'] at this
  -- a ratio strictly between 0 and 1
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ f x1 ≤ q * f x0 := by
    refine ⟨max (f x1 / f x0) (1 / 2), by positivity, max_lt ((div_lt_one f0).2 hlt) (by norm_num),
        ?_⟩
    rw [← div_le_iff₀ f0]; exact le_max_left _ _
  have hd : 0 < x1 - x0 := sub_pos.2 hx1
  set c := -log q / (x1 - x0) / 2 with hc
  have hlq : 0 < -log q := by linarith [log_neg hq0 hq1]
  have c0 : 0 < c := by positivity
  have tail : ∀ x ≥ x1, f x ≤ f x0 * exp (-(2 * c) * (x - x0)) := by
    intro x hx
    have hxx : 0 < x - x0 := by linarith
    set t := (x1 - x0) / (x - x0) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ 1 := by rw [ht, div_le_one hxx]; linarith
    have h1 := hf.le x0 x (1 - t) t (by linarith) t0.le (by ring)
    have ht' : t * (x - x0) = x1 - x0 := by rw [ht]; field_simp
    rw [show (1 - t) * x0 + t * x = x1 by linarith] at h1
    have h2 : f x0 ^ (1 - t) * f x ^ t ≤ f x0 ^ (1 - t) * (q * f x0 ^ t) := by
      refine h1.trans (hq.trans_eq ?_)
      rw [mul_left_comm, rpow_split f0.le (by linarith) t0.le (by ring)]
    have h3 := le_of_mul_le_mul_left h2 (rpow_pos_of_pos f0 _)
    have h4 := rpow_le_rpow (rpow_nonneg (hf.nonneg x) _) h3 (inv_nonneg.2 t0.le)
    rw [rpow_rpow_inv (hf.nonneg x) t0.ne', mul_rpow hq0.le (rpow_nonneg f0.le _),
      rpow_rpow_inv f0.le t0.ne', mul_comm] at h4
    refine h4.trans_eq ?_
    rw [rpow_def_of_pos hq0, hc, ht]
    congr 2
    field_simp
  refine ⟨c, c0, ?_⟩
  have hx1p : 0 < x1 := lt_trans hx0 hx1
  have ms : AEStronglyMeasurable (fun x => exp (c * x) * f x) volume :=
    (by fun_prop : Continuous fun x : ℝ => exp (c * x)).aestronglyMeasurable.mul hi.1
  rw [← Ioc_union_Ioi_eq_Ioi hx1p.le]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (hi.integrableOn.const_mul (exp (c * x1))) ms.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (hf.nonneg _))]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hf.nonneg _)
    exact mul_le_mul_of_nonneg_left hx.2 c0.le
  · have ie : IntegrableOn (fun x : ℝ => f x0 * exp (2 * c * x0) * exp (-c * x)) (Ioi x1) :=
      (integrableOn_exp_mul_Ioi (by linarith) _).const_mul _
    refine Integrable.mono' ie ms.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (hf.nonneg _))]
    refine (mul_le_mul_of_nonneg_left (tail x (le_of_lt hx)) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]; ring_nf

lemma exp_abs (hf : IsLogConcave f) (hi : Integrable f) :
    ∃ c > 0, Integrable fun x => exp (c * |x|) * f x := by
  obtain ⟨c1, h1, i1⟩ := right_tail hf hi
  obtain ⟨c2, h2, i2⟩ := right_tail hf.reflect hi.comp_neg
  refine ⟨min c1 c2, lt_min h1 h2, ?_⟩
  have ms : AEStronglyMeasurable (fun x => exp (min c1 c2 * |x|) * f x) volume :=
    (by fun_prop : Continuous fun x : ℝ => exp (min c1 c2 * |x|)).aestronglyMeasurable.mul hi.1
  have i3 : IntegrableOn (fun x => exp (c2 * -x) * f x) (Iio 0) := by
    have := ((integrable_indicator_iff measurableSet_Ioi).2 i2).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x < 0
    · simp [indicator, hx]
    · simp [indicator, hx]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine Integrable.mono' i3 ms.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx : x < 0 := hx
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (hf.nonneg _)), abs_of_neg hx]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hf.nonneg _)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
  · refine Integrable.mono' i1 ms.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (hf.nonneg _)), abs_of_pos hx]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hf.nonneg _)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le

lemma rpow_le_exp {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    ∃ K > 0, ∀ y : ℝ, 0 < y → y ^ s ≤ K * exp (c * y) := by
  set e := c / (s + 1) with he
  have e0 : 0 < e := by positivity
  refine ⟨exp (s * (-1 - log e)), exp_pos _, fun y hy => ?_⟩
  rw [rpow_def_of_pos hy, ← exp_add, exp_le_exp]
  have h1 := log_le_sub_one_of_pos (mul_pos e0 hy)
  rw [log_mul e0.ne' hy.ne'] at h1
  have h2 : s * e ≤ c := by
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hs
  have h4 := mul_le_mul_of_nonneg_right h2 hy.le
  nlinarith

/-- All moments of an integrable log-concave function are finite. -/
theorem moment_integrable (hf : IsLogConcave f) (hi : Integrable f) {s : ℝ} (hs : 0 ≤ s) :
    Integrable fun x => (1 + |x|) ^ s * f x := by
  obtain ⟨c, hc, i⟩ := exp_abs hf hi
  obtain ⟨K, hK, h⟩ := rpow_le_exp hs hc
  have ct : Continuous fun x : ℝ => (1 + |x|) ^ s :=
    (continuous_rpow_const hs).comp (by fun_prop)
  refine Integrable.mono' (i.const_mul (K * exp c)) (ct.aestronglyMeasurable.mul hi.1)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_of_nonneg (mul_nonneg (by positivity) (hf.nonneg _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg _)
  have := h (1 + |x|) (by positivity)
  rwa [mul_add, mul_one, exp_add, ← mul_assoc] at this

end LogConcaveMoments
