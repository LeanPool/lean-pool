/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogGain
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Euler
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.RowTest

/-! # Real inequalities for checking the covariance test on rectangles -/

public section

namespace Lieb.Scalar
open Real Lieb.Frame Lieb.Phase

variable {q x y u lo hi D L v m t : ℝ}

theorem resolvent_anti {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    averageResolvent b ≤ averageResolvent a := by
  apply intervalIntegral.integral_mono_on zero_le_one (resolvent_integrable (ha.trans hb))
    (resolvent_integrable ha)
  intro r hr
  simpa only [one_div] using one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hr.1 ha))
    (add_le_add_right (mul_le_mul_of_nonneg_left hb hr.1) 1)

theorem resolvent_lower (ht : 0 < t) (hm : 0 ≤ m) (hv : 0 < v) (hmv : m ≤ v)
    (hL : exp (t * v * L) ≤ 1 + t * v) : L ≤ averageResolvent (t*m) := by
  refine le_trans ?_ (resolvent_anti (mul_nonneg ht.le hm) (mul_le_mul_of_nonneg_left hmv ht.le))
  have h := (le_log_iff_exp_le (by positivity : 0 < 1+t*v)).mpr hL
  rw [log_averageResolvent (by positivity : 0 ≤ t*v)] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem lower_unthinned (hq : 0 < q) (hy : 0 < y) (hh : q ≤ hi)
    (hD : D ≤ q * y) :
    2*D / (1+hi^2) / exp (578/1000) ≤
      exp (log (retention q) + gain 1 y) := by
  rw [gain, ite_eq_left rfl, exp_add, exp_log (retention_pos hq), exp_sub, exp_log hy,
    ← mul_div_assoc, retention, div_mul_eq_mul_div, mul_assoc]
  have hi' := hq.trans_le hh
  have he := euler_bound
  gcongr

theorem lower_thinned (hq : 0 < q) (hy : 0 < y) (hh : q ≤ hi) (hd : 0 < D)
    (hD : D ≤ q * y) (hu : 0 < u) (hl : 0 < lo) (hlq : lo ≤ q) {J : ℝ}
    (hJ : J ≤ integral 0 1 u) :
    2 / (1+hi^2) * (D * lo / (lo + u*D)) * u * exp J ≤
      exp (log (retention q) + gain (1/(1+u*y)) y) := by
  have h₁ : D * lo / (lo + u*D) ≤ q*y / (1+u*y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hD hl.le
    have h' := mul_le_mul_of_nonneg_right hlq (show 0 ≤ u*D*y by positivity)
    linarith
  have h₂ : 2 / (1+hi^2) ≤ (2:ℝ)/(1+q^2) := by gcongr
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h₂ h₁ (by positivity) (by positivity)) hu.le)
    (exp_le_exp.mpr hJ) (by positivity) (by positivity)) (le_of_eq ?_)
  rw [gain_eq hu hy, exp_add, exp_log (retention_pos hq), exp_sub, exp_add, exp_add,
    exp_log hy, exp_log hu, exp_log (by positivity), retention]
  ring

theorem lower_D (s r : ℝ) (hl : lo ≤ q) (hh : q ≤ hi)
    (hw : x * q = s - (s - r) * q) (ht : 0 ≤ t) {l : ℝ} (hm : l ≤ m)
    (hd₁ : D ≤ lo * (1 + t * l) + 4 * (s - (s - r) * lo))
    (hd₂ : D ≤ hi * (1 + t * l) + 4 * (s - (s - r) * hi)) (hq : 0 ≤ q) :
    D ≤ q * (1 + 4*x + t*m) := by
  have h₁ : D ≤ q * (1+t*l) + 4*(s - (s-r)*q) := by
    rcases le_total 0 (1+t*l - 4*(s-r)) with h|h
    · linarith [mul_nonneg (sub_nonneg.mpr hl) h]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ht) hq]


theorem upper_cost {M β f : ℝ} (hM : 0 < M) (hb : 0 ≤ β)
    (hq : 0 < q) (hl : 0 ≤ lo) (hlq : lo ≤ q) (hh : q ≤ hi)
    (ht : 0 < t) (hm : q ≤ m) (hv : m ≤ v) (hw : x * q ≤ f)
    (hL : exp (t * v * L) ≤ 1 + t * v) (hle : L ≤ 1) :
    4*x*q/M + t*q * (1 - averageResolvent (t*m)) + β * ratio q ^ 2 * (q*(m-q)) ≤
      4*f/M + t*hi*(1-L) + β * ratio lo ^ 2 * (hi*(v-lo)) := by
  have hp := resolvent_lower ht (hq.le.trans hm) (hq.trans_le (hm.trans hv)) hv hL
  have he : ratio q ≤ ratio lo := by unfold ratio; gcongr
  have hr : 0 ≤ ratio q := by unfold ratio; positivity
  have hh' := hq.trans_le hh
  have hm' := sub_nonneg.mpr hm
  rw [mul_assoc 4]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · gcongr
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (by positivity : 0 ≤ t*q)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.mpr hle))
  · gcongr

end Lieb.Scalar
