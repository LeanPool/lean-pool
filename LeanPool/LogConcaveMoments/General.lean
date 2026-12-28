/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import LeanPool.LogConcaveMoments.Transfer
public import LeanPool.LogConcaveMoments.Needle
public import LeanPool.LogConcaveMoments.Tails

/-! Log-convexity of the normalized absolute moments of a centered log-concave density. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set Filter Topology

variable {f : ℝ → ℝ}

/-- The normalized absolute moment `(1 + s) ∫ |x| ^ s f`. -/
noncomputable def Mom (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 + s) * ∫ x, |x| ^ s * f x

lemma abs_moment_integrable (hf : IsLogConcave f) (hi : Integrable f) {s : ℝ} (hs : 0 ≤ s) :
    Integrable fun x => |x| ^ s * f x := by
  refine Integrable.mono' (moment_integrable hf hi hs)
    ((cont_abs_rpow hs).aestronglyMeasurable.mul hi.1) (Eventually.of_forall fun x => ?_)
  rw [norm_of_nonneg (mul_nonneg (by positivity) (hf.nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg _)
  exact rpow_le_rpow (abs_nonneg _) (by linarith) hs

lemma mom_pos (hf : IsLogConcave f) (hi : Integrable f) (hp : 0 < ∫ x, f x) {s : ℝ} (hs : 0 ≤ s) :
    0 < Mom f s := by
  have h0 : ∀ x, 0 ≤ |x| ^ s * f x := fun x => mul_nonneg (by positivity) (hf.nonneg _)
  have h1 : 0 ≤ ∫ x, |x| ^ s * f x := integral_nonneg h0
  rcases h1.eq_or_lt with h | h
  · exfalso
    have h2 := (integral_eq_zero_iff_of_nonneg h0 (abs_moment_integrable hf hi hs)).1 h.symm
    have h3 : f =ᵐ[volume] 0 := by
      filter_upwards [h2, Measure.ae_ne volume (0 : ℝ)] with x hx hx0
      have : 0 < |x| ^ s := rpow_pos_of_pos (abs_pos.2 hx0) _
      exact (mul_eq_zero.1 hx).resolve_left this.ne'
    rw [integral_congr_ae h3] at hp
    simp at hp
  · unfold Mom; positivity

lemma compact_ineq1 (hf : IsLogConcave f) (hi : Integrable f) {N : ℝ} (hN : 0 < N)
    (hs : ∀ x, x ∉ Icc (-N) N → f x = 0) (h1 : ∫ x, f x = 1) (hm : ∫ x, x * f x = 0)
    {r t p q : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    Mom f (p * r + q * t) ≤ Mom f r ^ p * Mom f t ^ q := by
  have hs0 : 0 ≤ p * r + q * t := by positivity
  have A0 := mom_pos hf hi (by rw [h1]; exact one_pos) hr
  have B0 := mom_pos hf hi (by rw [h1]; exact one_pos) ht
  set T := Mom f r ^ p * Mom f t ^ q with hT
  have T0 : 0 < T := by positivity
  set k1 := T / Mom f r with hk1
  set k2 := T / Mom f t with hk2
  have k10 : 0 < k1 := by positivity
  have k20 : 0 < k2 := by positivity
  have kk : k1 ^ p * k2 ^ q = 1 := by
    rw [hk1, hk2, div_rpow T0.le A0.le, div_rpow T0.le B0.le, div_mul_div_comm,
      rpow_split T0.le hp hq h, ← hT, div_self T0.ne']
  have c1 := cont_abs_rpow hs0
  have c2 := cont_abs_rpow hr
  have c3 := cont_abs_rpow ht
  have main := transfer (h := fun x => (1 + (p * r + q * t)) * |x| ^ (p * r + q * t)
      - p * k1 * (1 + r) * |x| ^ r - q * k2 * (1 + t) * |x| ^ t) (by fun_prop) (by
    intro α β l m hαβ hmean
    have n := needle_ineq hαβ hmean hr ht hp hq h
    set Jr := (1 + r) * ∫ y in α..β, |y - m| ^ r * exp (l * y) with hJr
    set Jt := (1 + t) * ∫ y in α..β, |y - m| ^ t * exp (l * y) with hJt
    have Jr0 : 0 ≤ Jr := mul_nonneg (by linarith)
      (intervalIntegral.integral_nonneg hαβ.le fun y _ => by positivity)
    have Jt0 : 0 ≤ Jt := mul_nonneg (by linarith)
      (intervalIntegral.integral_nonneg hαβ.le fun y _ => by positivity)
    have g := geom_mean_le_arith_mean2_weighted hp hq (mul_nonneg k10.le Jr0)
      (mul_nonneg k20.le Jt0) h
    rw [mul_rpow k10.le Jr0, mul_rpow k20.le Jt0, mul_mul_mul_comm, kk, one_mul] at g
    have d1 : Continuous fun y : ℝ => |y - m| ^ (p * r + q * t) * exp (l * y) :=
      (c1.comp (continuous_sub_right m)).mul (by fun_prop)
    have d2 : Continuous fun y : ℝ => |y - m| ^ r * exp (l * y) :=
      (c2.comp (continuous_sub_right m)).mul (by fun_prop)
    have d3 : Continuous fun y : ℝ => |y - m| ^ t * exp (l * y) :=
      (c3.comp (continuous_sub_right m)).mul (by fun_prop)
    have e : ∀ y : ℝ, ((1 + (p * r + q * t)) * |y - m| ^ (p * r + q * t) - p * k1 * (1 + r) * |y
        - m| ^ r
        - q * k2 * (1 + t) * |y - m| ^ t) * exp (l * y) =
        (1 + (p * r + q * t)) * (|y - m| ^ (p * r + q * t) * exp (l * y))
        - p * k1 * (1 + r) * (|y - m| ^ r * exp (l * y))
        - q * k2 * (1 + t) * (|y - m| ^ t * exp (l * y)) := fun y => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rw [hJr, hJt] at g n
    linarith) hf hi hN hs h1 hm
  have i1 := abs_moment_integrable hf hi hs0
  have i2 := abs_moment_integrable hf hi hr
  have i3 := abs_moment_integrable hf hi ht
  have e : ∀ x : ℝ, ((1 + (p * r + q * t)) * |x| ^ (p * r + q * t) - p * k1 * (1 + r) * |x| ^ r
      - q * k2 * (1 + t) * |x| ^ t) * f x = (1 + (p * r + q * t)) * (|x| ^ (p * r + q * t) * f x)
      - p * k1 * (1 + r) * (|x| ^ r * f x) - q * k2 * (1 + t) * (|x| ^ t * f x) := fun x => by ring
  simp only [e] at main
  rw [integral_sub (by exact (i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _),
    integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at main
  have e1 : k1 * Mom f r = T := by rw [hk1]; field_simp
  have e2 : k2 * Mom f t = T := by rw [hk2]; field_simp
  have : Mom f (p * r + q * t) - p * (k1 * Mom f r) - q * (k2 * Mom f t) ≤ 0 := by
    refine le_trans (le_of_eq ?_) main
    simp only [Mom]; ring
  rw [e1, e2] at this
  have : p * T + q * T = T := by rw [← add_mul, h, one_mul]
  linarith

lemma compact_ineq (hf : IsLogConcave f) (hi : Integrable f) {N : ℝ} (hN : 0 < N)
    (hs : ∀ x, x ∉ Icc (-N) N → f x = 0) (h1 : 0 < ∫ x, f x) (hm : ∫ x, x * f x = 0)
    {r t p q : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    Mom f (p * r + q * t) ≤ Mom f r ^ p * Mom f t ^ q := by
  set c := (∫ x, f x)⁻¹ with hc
  have c0 : 0 < c := inv_pos.2 h1
  have e : ∀ s, Mom (fun x => c * f x) s = c * Mom f s := by
    intro s
    simp only [Mom, mul_left_comm _ c, integral_const_mul]
  have := compact_ineq1 (hf.scale c0.le) (hi.const_mul c) hN (fun x hx => by rw [hs x hx, mul_zero])
    (by rw [integral_const_mul, hc]; field_simp)
    (by simp only [mul_left_comm _ c, integral_const_mul, hm, mul_zero]) hr ht hp hq h
  rw [e, e, e, mul_rpow c0.le (mom_pos hf hi h1 hr).le, mul_rpow c0.le (mom_pos hf hi h1 ht).le,
    mul_mul_mul_comm, rpow_split c0.le hp hq h] at this
  exact le_of_mul_le_mul_left this c0

/-- Dominated convergence for the truncated and recentred moments. -/
lemma trunc_tendsto (hf : IsLogConcave f) (hi : Integrable f) {m : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => ∫ x, |x - m n| ^ s * (Icc (-(n : ℝ)) n).indicator f x) atTop
      (𝓝 (∫ x, |x| ^ s * f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (1 + |x|) ^ s * f x) ?_ ?_
    (moment_integrable hf hi hs) ?_
  · refine Eventually.of_forall fun n => ?_
    exact ((cont_abs_rpow hs).comp (continuous_sub_right (m n))).aestronglyMeasurable.mul
      (hi.1.indicator measurableSet_Icc)
  · have : ∀ᶠ n in atTop, |m n| ≤ 1 := by
      have := (hm.abs).eventually (eventually_le_nhds (show |(0 : ℝ)| < 1 by simp))
      exact this
    filter_upwards [this] with n hn
    refine Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ (Icc (-(n : ℝ)) n).indicator f x := indicator_nonneg (fun x _ => hf.nonneg x) x
    rw [norm_of_nonneg (mul_nonneg (by positivity) h0)]
    refine mul_le_mul ?_ (indicator_le_self' (fun x _ => hf.nonneg x) x) h0 (by positivity)
    refine rpow_le_rpow (abs_nonneg _) ?_ hs
    exact (abs_sub _ _).trans (by linarith)
  · refine Eventually.of_forall fun x => ?_
    refine Tendsto.mul ?_ ?_
    · have := (cont_abs_rpow hs).tendsto (x - 0)
      have h2 : Tendsto (fun n => x - m n) atTop (𝓝 (x - 0)) := tendsto_const_nhds.sub hm
      rw [sub_zero] at this h2
      exact this.comp h2
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop k] with n hn
      have : |x| ≤ n := hk.trans (by exact_mod_cast hn)
      rw [indicator_of_mem (abs_le.1 this)]

theorem mom_ineq (hf : IsLogConcave f) (hi : Integrable f) (h1 : 0 < ∫ x, f x)
    (hm : ∫ x, x * f x = 0)
    {r t p q : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    Mom f (p * r + q * t) ≤ Mom f r ^ p * Mom f t ^ q := by
  set g : ℕ → ℝ → ℝ := fun n => (Icc (-(n : ℝ)) n).indicator f with hg
  have gi : ∀ n, Integrable (g n) := fun n => hi.indicator measurableSet_Icc
  have hxf : Integrable fun x => x * f x := by
    refine Integrable.mono' (abs_moment_integrable hf hi zero_le_one)
      (continuous_id.aestronglyMeasurable.mul hi.1) (Eventually.of_forall fun x => ?_)
    rw [rpow_one, norm_mul, norm_of_nonneg (hf.nonneg x), norm_eq_abs]
  have xg : ∀ n x, x * g n x = (Icc (-(n : ℝ)) n).indicator (fun x => x * f x) x := by
    intro n x; simp only [hg, indicator]; split_ifs <;> simp
  have gxi : ∀ n, Integrable fun x => x * g n x := by
    intro n; simp only [xg]; exact hxf.indicator measurableSet_Icc
  have tM : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, f x)) := by
    have := trunc_tendsto hf hi (m := fun _ => 0) tendsto_const_nhds le_rfl
    simpa using this
  have tX : Tendsto (fun n => ∫ x, x * g n x) atTop (𝓝 0) := by
    rw [← hm]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |x * f x|)
      (Eventually.of_forall fun n => (gxi n).1) (Eventually.of_forall fun n =>
        Eventually.of_forall fun x => ?_) hxf.abs (Eventually.of_forall fun x => ?_)
    · rw [xg, norm_eq_abs]
      simp only [indicator]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop k] with n hn
      have : |x| ≤ n := hk.trans (by exact_mod_cast hn)
      rw [xg, indicator_of_mem (abs_le.1 this)]
  set m : ℕ → ℝ := fun n => (∫ x, x * g n x) / ∫ x, g n x with hmdef
  have tm : Tendsto m atTop (𝓝 0) := by
    have := tX.div tM h1.ne'
    rwa [zero_div] at this
  have tA : ∀ s, 0 ≤ s → Tendsto (fun n => Mom (fun x => g n (x + m n)) s) atTop (𝓝 (Mom f s)) := by
    intro s hs
    have := (trunc_tendsto hf hi tm hs).const_mul (1 + s)
    refine this.congr fun n => ?_
    simp only [Mom]
    rw [← integral_add_right_eq_self (fun x => |x - m n| ^ s * g n x) (m n)]
    simp
  refine le_of_tendsto_of_tendsto (tA _ (by positivity))
    (((tA r hr).rpow_const (Or.inr hp)).mul ((tA t ht).rpow_const (Or.inr hq))) ?_
  filter_upwards [tM.eventually (eventually_gt_nhds h1)] with n hn
  refine compact_ineq (N := n + |m n| + 1) ((hf.trunc _ _).shift (m n)) ((gi n).comp_add_right (m
      n))
    (by positivity) ?_ ?_ ?_ hr ht hp hq h
  · intro x hx
    refine indicator_of_notMem (fun hh => hx ?_) _
    have h3 := le_abs_self (m n); have h4 := neg_abs_le (m n)
    constructor <;> linarith [hh.1, hh.2]
  · rwa [integral_add_right_eq_self (g n) (m n)]
  · rw [← integral_sub_right_eq_self (fun x => x * g n (x + m n)) (m n)]
    simp only [sub_add_cancel, sub_mul]
    rw [integral_sub (gxi n) ((gi n).const_mul _), integral_const_mul]
    simp only [hmdef]
    field_simp
    simp

theorem mom_logConvex (hf : IsLogConcave f) (hi : Integrable f) (h1 : 0 < ∫ x, f x)
    (hm : ∫ x, x * f x = 0) : ConvexOn ℝ (Ici 0) fun s => log (Mom f s) := by
  refine ⟨convex_Ici _, fun r hr t ht p q hp hq h => ?_⟩
  have A := mom_pos hf hi h1 (mem_Ici.1 hr)
  have B := mom_pos hf hi h1 (mem_Ici.1 ht)
  have hr' : (0 : ℝ) ≤ r := hr
  have ht' : (0 : ℝ) ≤ t := ht
  have := log_le_log (mom_pos hf hi h1 (by positivity)) (mom_ineq hf hi h1 hm hr' ht' hp hq h)
  rwa [log_mul (by positivity) (by positivity), log_rpow A, log_rpow B] at this

end LogConcaveMoments
