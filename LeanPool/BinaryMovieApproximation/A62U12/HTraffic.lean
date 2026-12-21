/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.FCurrent

/-! Whole-movie traffic: convex dual tangent plus the quadratic clock
dilation penalty, and the exact inverse-tolerance coefficient. -/

@[expose] public section
noncomputable section
namespace A62U12
open Set
/-- Poisson divergence term `y log (y/x) - y + x`. -/
def dP (y x : ℝ) := y * Real.log (y/x) - y + x

theorem poisson_tangent_three {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * Real.log 3 - 2*x ≤ dP y x := by
  have h := entropy_minorant hy (show 0 < 3*x by positivity)
  have he : Real.log (y/(3*x)) = Real.log (y/x) - Real.log 3 := by
    rw [← Real.log_div (div_ne_zero hy.ne' hx.ne') (by norm_num)]; congr 1; ring
  unfold entropyTerm at h; rw [he] at h; unfold dP; nlinarith

/-- Remainder `t²/2 - log (1+t) + t/(1+t)` used in the traffic bound. -/
def quadGap (t : ℝ) := t^2/2 - Real.log (1+t) + t/(1+t)

theorem quadGap_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt quadGap (t-t/(1+t)^2) t := by
  have hp : 0 < 1+t := by linarith
  have d := (hasDerivAt_id t).const_add 1
  have h := ((((hasDerivAt_id t).pow 2).div_const 2).sub (d.log hp.ne')).add
    ((hasDerivAt_id t).div d hp.ne')
  convert h using 1
  · rfl
  · simp only [id_eq]; field_simp; ring

theorem dilation_penalty_le {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1+t) - t/(1+t) ≤ t^2/2 := by
  have hm : MonotoneOn quadGap (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (quadGap_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => (quadGap_deriv (interior_subset hx)).hasDerivWithinAt)
    intro x hx; have hp : 0 ≤ x := interior_subset hx
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < (1+x)^2)).mpr
    nlinarith [sq_nonneg x, mul_nonneg hp (sq_nonneg x)]
  have := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  simp [quadGap] at this
  linarith

theorem inverse_traffic_floor {K b u m ε x y h : ℝ}
    (hK : 0 ≤ K) (hb : 0 < b) (hu : 0 < u) (hm : 0 < m) (hε : 0 < ε)
    (hx : 0 < x) (hy : 0 < y) (hscale : h = 4 * ε / (u * m))
    (hX : x ≤ ε / u) (hY : 3 * (ε / u) ≤ y)
    (hbudget : dP y x ≤ K * (Real.log (1 + h / b) - (h / b) / (1 + h / b))) :
    b^2*u*m^2*(3*Real.log 3-2)/(8*ε) ≤ K := by
  have hh : 0 < h := hscale ▸ by positivity
  have ht := poisson_tangent_three hx hy
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  have hp := mul_le_mul_of_nonneg_right hY hl
  have hf := mul_le_mul_of_nonneg_left (dilation_penalty_le (div_pos hh hb).le) hK
  have hk : (ε/u)*(3*Real.log 3-2) ≤ K*((h/b)^2 / 2) := by linarith
  rw [hscale] at hk; field_simp [hu.ne',hm.ne',hb.ne',hε.ne'] at hk ⊢
  nlinarith [mul_pos hε (mul_pos hu hm)]
end A62U12
