/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Integrals

/-! # The response condition near zero shift -/

public section

namespace Lieb.Response
open Real

/-- The affine threshold used to select parameters for the response comparison. -/
@[expose] noncomputable def w (q : ℝ) := 59/100 - (59/100-14/100)*q

/-- The scalar inequality comparing the linear-plus-retention bound with the two averaged
responses. -/
@[expose] def Holds (x q : ℝ) : Prop :=
  b*x*q + α * (Frame.ratio q ^ 2 - 1) * q * (15/4-q) ≤
    (1-θ) * (ψ 0 (a*x) - D*L q*Δ q (a*x)) + θ*ψ (L q) (p*x) + log (Phase.retention q)

variable {x u q r : ℝ}

theorem L_nonneg (hq : 0 ≤ q) (hr : q ≤ 1) : 0 ≤ L q :=
  mul_nonneg (mul_nonneg (by norm_num [κ]) hq) (by linarith)

theorem L_mono (hq : q ≤ r) (hr : r ≤ 1) : L q ≤ L r := by
  unfold L κ
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 15/4-q-r by linarith)]

theorem w_anti (hq : q ≤ r) : w r ≤ w q := by unfold w; linarith

theorem w_pos (hq : q ≤ 1) : 0 < w q := by unfold w; linarith

theorem ratio_ge (hq : 0 ≤ q) (hr : q ≤ 1) : 1 ≤ Frame.ratio q := by
  rw [Frame.ratio, le_div_iff₀ (by positivity)]
  nlinarith

theorem ratio_anti (hq : 0 ≤ q) (hr : q ≤ r) : Frame.ratio r ≤ Frame.ratio q := by
  unfold Frame.ratio
  gcongr

theorem ψ_quad (hu : 0 ≤ u) : 303/1000*u - 303/4000*u^2 ≤ ψ 0 u := by
  have hm : Mean (fun x => 303/1000*(u*x)-303/8000*(u*x)^2)
      (303/1000*u - 303/4000*u^2) := by
    refine (Mean.quadratic 0 (303/1000*u) (-(303/8000*u^2))).congr (fun x => ?_) ?_ <;> ring
  apply hm.mono (mean_ψ le_rfl hu)
  intro x _
  apply le_max_of_le_left
  unfold f
  split
  · linarith [sq_nonneg (u*x)]
  · linarith [sq_nonneg (u*x-4), log_nonneg (show 1 ≤ u*x/2 by linarith)]

theorem Δ_quad (u : ℝ) : Δ 1 u ≤ 2/5*u^2 := by
  have hm : Mean (fun x => (1/5)*(u*x)^2) (2/5*u^2) := by
    refine (Mean.square.mul (1/5*u^2)).congr (fun x => ?_) ?_ <;> ring
  apply (mean_Δ one_pos _).mono hm
  intro x _
  apply max_le _ (by positivity)
  rw [div_one]
  unfold D g
  split
  · linarith [sq_nonneg (u*x-5/8)]
  · nlinarith [show 2 ≤ u*x by linarith]

theorem small_shift (hx : 0 ≤ x) (hu : x ≤ 6 / 1000) : Holds x 1 := by
  have hψ := ψ_quad (show 0 ≤ a*x from mul_nonneg (by norm_num [a]) hx)
  have hΔ := Δ_quad (a*x)
  have hp := ψ_nonneg (L 1) (p*x)
  rw [Holds, show Phase.retention 1 = 1 by norm_num [Phase.retention], log_one,
    show Frame.ratio 1 = 1 by norm_num [Frame.ratio]]
  unfold b a θ p D L κ at *
  linarith [mul_nonneg hx (sub_nonneg.mpr hu)]

end Lieb.Response
