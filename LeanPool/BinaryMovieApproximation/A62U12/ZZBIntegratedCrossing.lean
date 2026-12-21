/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ9WrappedCrossing
public import LeanPool.BinaryMovieApproximation.A62U12.ZZAAgeIntegrals

/-! Wrong early stops for a specified threshold are controlled for all
physical ages, including the length-weighted central-visit error. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open scoped NNReal
open Real MeasureTheory Set Filter
theorem crossing_range (R n : ℕ) (t : ℝ≥0) (z a : ℝ) :
    0≤crossing R n t z a ∧ crossing R n t z a≤1 := by
  have lo (x y : ℕ) : 0 ≤ (if bad t z a ((signed R ((x:ℤ)-y):ℝ)/n) then (1:ℝ) else 0) :=
    by split <;> norm_num
  refine ⟨tsum_nonneg fun x => mul_nonneg (pm_nonneg _ _) (tsum_nonneg fun y => mul_nonneg
    (pm_nonneg _ _) (lo x y)),?_⟩
  apply pair_bound (g:=fun _ _ => 1) ⟨fun _ => 1, fun _ => poisson_zero _,poisson_zero _⟩ lo
  intro x y; split <;> norm_num
theorem crossing_meas (R n : ℕ) (z a : ℝ) :
    Measurable (fun t : ℝ => crossing R n t.toNNReal z a) := by
  unfold crossing pairMean
  apply Measurable.tsum; intro x; apply Measurable.mul
  · unfold pm; fun_prop
  · apply Measurable.tsum; intro y; apply Measurable.mul
    · unfold pm; fun_prop
    · apply Measurable.ite _ measurable_const measurable_const
      let r := (signed R ((x:ℤ)-y):ℝ)/n
      have mh : Measurable (fun t : ℝ => (t.toNNReal:ℝ)) := by fun_prop
      exact ((measurableSet_le mh (measurable_const (a:=z))).inter
        (measurableSet_le (measurable_const (a:=z+a)) (measurable_const (a:=r)))).union
        ((measurableSet_le (measurable_const (a:=z)) mh).inter
        (measurableSet_le (measurable_const (a:=r)) (measurable_const (a:=z-a))))

theorem weighted_point (R n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z a : ℝ)
    (hn : 0 < n) (hR : 0 < R) (ha : 0 < |t - z| + a) :
    wt t*crossing R n t.toNNReal z a ≤
      (225/(n:ℝ)^2)*profile z a t+(3*(n:ℝ)/R)*(wt t*t) := by
  have h := crossing_bound R n t.toNNReal z a hn hR (by simpa [Real.coe_toNNReal _ ht] using ha)
  rw [Real.coe_toNNReal _ ht] at h
  have w := mul_le_mul_of_nonneg_left h (wt_bounds ht).1
  have p := div_le_div_of_nonneg_right (numerator ht (show (1:ℝ)≤n by exact_mod_cast hn))
    (show (0:ℝ) ≤ ((n:ℝ)*(|t-z|+a))^4 by positivity)
  calc
    _ ≤ _ := w
    _ = wt t*(27*((n:ℝ)*t)^2+3*((n:ℝ)*t))/((n:ℝ)*(|t-z|+a))^4 +
        3*n/R*(wt t*t) := by ring
    _ ≤ 225*(n:ℝ)^2/((n:ℝ)*(|t-z|+a))^4 + 3*n/R*(wt t*t) := add_le_add p le_rfl
    _ = _ := by unfold profile; field_simp

/-- Positive-time weighted integral of the crossing error for one ring and threshold. -/
def error (R n : ℕ) (z a : ℝ) := ∫ t : ℝ in Ioi 0, wt t*crossing R n t.toNNReal z a
private theorem wt_integr : IntegrableOn wt (Ioi 0) := by
  have integr (k : ℕ) : IntegrableOn (fun t : ℝ => t^k*exp (-t)) (Ioi 0) := by
    by_contra h; have g := gamma_age k; rw [integral_undef h] at g
    have q : (0:ℝ)<k.factorial := by positivity
    linarith
  convert (integr 0).add (integr 1) using 1
  ext t; dsimp [wt]; ring
theorem error_integrable (R n : ℕ) (z a : ℝ) :
    IntegrableOn (fun t : ℝ => wt t*crossing R n t.toNNReal z a) (Ioi 0) := by
  apply wt_integr.mono' ((show Measurable wt
    by unfold wt; fun_prop).mul (crossing_meas ..)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have w := (wt_bounds ht.out.le).1; have p := crossing_range R n t.toNNReal z a
  change ‖wt t*crossing R n t.toNNReal z a‖≤wt t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg w p.1)]
  exact mul_le_of_le_one_right w p.2
theorem age_integr : IntegrableOn (fun t : ℝ => wt t*t) (Ioi 0) := by
  by_contra h; have g := biased_age; rw [integral_undef h] at g; norm_num at g

/-- Exact seam contribution 9n/R; R=B n gives 9/B at every level. -/
theorem early_error (R n : ℕ) (z : ℝ) {a : ℝ} (ha : 0 < a) (hn : 0 < n) (hR : 0 < R) :
    error R n z a ≤ 150/((n:ℝ)^2*a^3)+9*(n:ℝ)/R := by
  have h0 := (profile_integrable z ha).integrableOn (s:=Ioi (0:ℝ))
  have h1 := h0.const_mul (225/(n:ℝ)^2)
  have h2 := age_integr.const_mul (3*(n:ℝ)/R)
  have hi := integral_mono_ae (error_integrable R n z a) (h1.add h2)
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      exact weighted_point R n ht.out.le z a hn hR (by positivity))
  have q := setIntegral_le_integral (s:=Ioi (0:ℝ)) (profile_integrable z ha)
    (ae_of_all _ (fun x => by unfold profile; positivity))
  rw [profile_area z ha] at q
  calc
    _ ≤ _ := hi
    _ = (225/(n:ℝ)^2)*(∫ t : ℝ in Ioi 0, profile z a t)+(3*(n:ℝ)/R)*3 := by
      simp only [Pi.add_apply,integral_add h1 h2,integral_const_mul,biased_age]
    _ ≤ (225/(n:ℝ)^2)*(2/(3*a^3))+(3*(n:ℝ)/R)*3 := by gcongr
    _ = _ := by ring
end A62U12.Accuracy
