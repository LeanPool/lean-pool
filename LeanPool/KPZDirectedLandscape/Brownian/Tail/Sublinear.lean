/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The maximal tail on dyadic windows implies almost-sure sublinear growth.
Time reversal transfers the centered result to the negative ray. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private def dyadicAbsHit (ε : ℝ) (n : ℕ) : Set C(ℝ, ℝ) :=
  {f | ∃ t ∈ Icc (0 : ℝ) (2 ^ (n + 1)), ε * 2 ^ n ≤ |f t - f 0|}

private theorem dyadicAbsHit_measure_le {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (W : Measure C(ℝ, ℝ)) (dyadicAbsHit ε n) ≤
      4 * (ENNReal.ofReal (Real.exp (-(ε ^ 2 / 8)))) ^ n := by
  let T : ℝ≥0 := 2 ^ (n + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have h := measure_abs_max_le hW 0 hT
    (show 0 < ε * (2 : ℝ) ^ n from mul_pos hε (by positivity))
  have hpow : (T : ℝ) = 2 ^ (n + 1) := by
    simp only [T, NNReal.coe_pow, NNReal.coe_ofNat]
  simp only [hpow, zero_add, zero_mul, sub_zero] at h
  change (W : Measure C(ℝ, ℝ)) (dyadicAbsHit ε n) ≤ _ at h
  have he : -(ε * (2 : ℝ) ^ n) ^ 2 / (4 * 2 ^ (n + 1)) =
      -(ε ^ 2 / 8) * 2 ^ n := by
    rw [pow_succ]
    have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast n.lt_two_pow_self.le
  have hmul : -(ε ^ 2 / 8) * (2 : ℝ) ^ n ≤ -(ε ^ 2 / 8) * (n : ℝ) :=
    mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr (by positivity))
  rw [he] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (n : ℝ),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hmul) (by norm_num))

private theorem ae_eventually_no_dyadicAbsHit {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ f ∂(W : Measure C(ℝ, ℝ)), ∀ᶠ n in atTop, f ∉ dyadicAbsHit ε n := by
  let r := ENNReal.ofReal (Real.exp (-(ε ^ 2 / 8)))
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by
    positivity)))
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (dyadicAbsHit_measure_le hW hε))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by norm_num) (tsum_geometric_lt_top.mpr hr).ne

private theorem ae_sublinear_centered_atTop {W : PathLaw} (hW : is_two_sided_wiener₂ W) :
    ∀ᵐ f ∂(W : Measure C(ℝ, ℝ)),
      Tendsto (fun t : ℝ => f t / |t|) atTop (𝓝 0) := by
  have hgood : ∀ᵐ f ∂(W : Measure C(ℝ, ℝ)), ∀ q : {q : ℚ // 0 < q},
      ∀ᶠ n in atTop, f ∉ dyadicAbsHit (q.val : ℝ) n :=
    ae_all_iff.mpr fun q => ae_eventually_no_dyadicAbsHit hW (by exact_mod_cast q.property)
  filter_upwards [hW.1, hgood] with f hf hfGood
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfGood ⟨q, by exact_mod_cast hq⟩)
  refine eventually_atTop.mpr ⟨2 ^ N, fun t ht => ?_⟩
  have hOne : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have htpos : 0 < t := zero_lt_one.trans_le (hOne.trans ht)
  obtain ⟨n, hn, hnt⟩ := exists_nat_pow_near (hOne.trans ht) (by norm_num : (1 : ℝ) < 2)
  have hNn : N ≤ n := by
    by_contra! h
    have hp : (2 : ℝ) ^ (n + 1) ≤ 2 ^ N :=
      pow_le_pow_right₀ (by norm_num) h
    exact hnt.not_ge (hp.trans ht)
  have hsmall : |f t - f 0| < (q : ℝ) * (2 : ℝ) ^ n := by
    refine lt_of_not_ge (fun h => hN n hNn ?_)
    exact ⟨t, ⟨htpos.le, hnt.le⟩, h⟩
  rw [hf, sub_zero] at hsmall
  rw [Real.dist_eq, sub_zero, abs_div, abs_abs, abs_of_pos htpos,
    div_lt_iff₀ htpos]
  calc
    |f t| < (q : ℝ) * 2 ^ n := hsmall
    _ ≤ (q : ℝ) * t := mul_le_mul_of_nonneg_left hn hq.le
    _ < ε * t := mul_lt_mul_of_pos_right hqε htpos

theorem ae_tendsto_sublinear {W : PathLaw} {m : ℝ} (hW : is_two_sided_brownian 2 m W) :
    ∀ᵐ f ∂(W : Measure C(ℝ, ℝ)),
      Tendsto (fun t : ℝ => (f t - m * t) / |t|) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => (f t - m * t) / |t|) atBot (𝓝 0) := by
  let V := W.map (addDrift (-m))
  have hV : is_two_sided_wiener₂ V := by
    change is_two_sided_brownian 2 0 V
    simpa only [add_neg_cancel] using is_two_sided_brownian_map_addDrift hW (-m)
  let reverse (f : C(ℝ, ℝ)) := f.comp ⟨Neg.neg, continuous_neg⟩
  have hlaw : HasLaw reverse (V : Measure C(ℝ, ℝ)) (V : Measure C(ℝ, ℝ)) :=
    hasLaw_time_reverse hV (by
      simpa only [neg_zero] using (show is_two_sided_brownian 2 0 V from hV))
  have htop := ae_sublinear_centered_atTop hV
  have hreverse : ∀ᵐ f ∂(V : Measure C(ℝ, ℝ)),
      Tendsto (fun t : ℝ => reverse f t / |t|) atTop (𝓝 0) := by
    apply ae_of_ae_map hlaw.aemeasurable
      (p := fun f => Tendsto (fun t : ℝ => f t / |t|) atTop (𝓝 0))
    rw [hlaw.map_eq]
    exact htop
  have hboth : ∀ᵐ f ∂(V : Measure C(ℝ, ℝ)),
      Tendsto (fun t : ℝ => f t / |t|) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => f t / |t|) atBot (𝓝 0) := by
    filter_upwards [htop, hreverse] with f hf hr
    refine ⟨hf, ?_⟩
    simpa only [Function.comp_def, reverse, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      neg_neg, abs_neg] using hr.comp tendsto_neg_atBot_atTop
  have hcenter := ae_of_ae_map (measurable_addDrift (-m)).aemeasurable
    (by simpa only [V, ProbabilityMeasure.toMeasure_map] using hboth)
  simpa only [addDrift, ContinuousMap.coe_mk, neg_mul, sub_eq_add_neg] using hcenter

end KPZDirectedLandscape.Brownian
