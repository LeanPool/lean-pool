/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Bounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Euler
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.GainCheck

/-! # Logarithmic lower bound as the retention probability tends to zero -/

public section

namespace Lieb.Response
open Real MeasureTheory Set Scalar

variable {q u x c : ℝ}

theorem f_log (hu : 0 < u) : 69/100 + log (u/2) ≤ f u := by
  unfold f
  split
  · nlinarith [log_le_sub_one_of_pos (show 0 < u/2 by positivity)]
  · exact le_rfl

theorem ψ_log (hu : 0 < u) (hq : 0 < q) (hc : 0 ≤ c) :
    69/100 + log (u*q/2) - 578/1000 - c ≤ ψ c u + log q := by
  have hl : Mean log (-eulerMascheroniConstant) := by
    refine ⟨Integrable.of_integral_ne_zero ?_, integral_log_mul_exp_neg⟩
    rw [integral_log_mul_exp_neg]
    linarith [one_half_lt_eulerMascheroniConstant]
  have h := ((Mean.const (69/100+log (u/2)-c)).add hl).mono (mean_ψ hc hu.le)
    (fun z hz => le_max_of_le_left (by
      have hi := f_log (mul_pos hu hz)
      rw [mul_div_right_comm, log_mul (by positivity) hz.ne'] at hi
      linarith))
  rw [mul_div_right_comm, log_mul (by positivity) hq.ne']
  linarith [euler_bound]

private theorem log_a : 97/100 ≤ log (a * w (4/100) / 2) := by
  let e : Frac := ⟨97,100,by decide⟩
  let o : Frac := ⟨264836,100000,by decide⟩
  have h := (Frac.exp_up (x := e) (by decide +kernel)).trans
    (Frac.le_iff.mp (show e.up.le o = true by decide +kernel))
  rw [le_log_iff_exp_le (by norm_num [a,w])]
  norm_num [a,w,e,o,Frac.val_mk] at h ⊢
  exact h

private theorem log_p : -(124/100) ≤ log (p * w (4/100) / 2) := by
  let e : Frac := ⟨124,100,by decide⟩
  let o : Frac := ⟨1000000,290004,by decide⟩
  have h := (Frac.le_iff.mp (show o.le e.down = true by decide +kernel)).trans (Frac.down_exp e)
  rw [le_log_iff_exp_le (by norm_num [p,w]), exp_neg,
    inv_le_comm₀ (exp_pos _) (by norm_num [p,w])]
  norm_num [p,w,e,o,Frac.val_mk] at h ⊢
  exact h

private theorem log_ratio : 69/100 ≤ log (Frame.ratio (4/100)) := by
  let e : Frac := ⟨69,100,by decide⟩
  let o : Frac := ⟨1250,626,by decide⟩
  have h := (Frac.exp_up (x := e) (by decide +kernel)).trans
    (Frac.le_iff.mp (show e.up.le o = true by decide +kernel))
  rw [le_log_iff_exp_le (by norm_num [Frame.ratio])]
  norm_num [Frame.ratio,e,o,Frac.val_mk] at h ⊢
  exact h

theorem ratio_cost (hq : 0 < q) (hr : q ≤ 1) :
    α * (Frame.ratio q ^ 2 - 1) * q * (15/4-q) ≤ α*3*q*(15/4) := by
  have hl := ratio_ge hq.le hr
  have hu := ratio_anti (show (0:ℝ) ≤ 0 by norm_num) hq.le
  rw [show Frame.ratio 0 = 2 by norm_num [Frame.ratio]] at hu
  have hα : 0 < α := by norm_num [α,κ,θ,D]
  gcongr <;> nlinarith

theorem small_retention (hq : 0 < q) (hh : q ≤ 4 / 100) (he : x * q = w q) : Holds x q := by
  have hr : q ≤ 1 := by linarith
  have hw := w_pos hr
  have hx : 0 < x := pos_of_mul_pos_left (he.symm ▸ hw : 0 < x*q) hq.le
  have ha : 0 < a := by norm_num [a]
  have hp : 0 < p := by norm_num [p]
  have h₁ := ψ_log (mul_pos ha hx) hq (le_refl 0)
  have h₂ := ψ_log (mul_pos hp hx) hq (L_nonneg hq.le hr)
  rw [mul_assoc, he] at h₁ h₂
  have hg := w_pos (show (4:ℝ)/100 ≤ 1 by norm_num)
  have h₃ := log_a.trans (log_le_log (by positivity) (show a*w (4/100)/2 ≤ a*w q/2 by
    gcongr; exact w_anti hh))
  have h₄ := log_p.trans (log_le_log (by positivity) (show p*w (4/100)/2 ≤ p*w q/2 by
    gcongr; exact w_anti hh))
  have h₅ := log_ratio.trans (log_le_log (by unfold Frame.ratio; positivity) (ratio_anti hq.le hh))
  have h₆ : D*L q*Δ q (a*x) ≤ D*L q*D :=
    mul_le_mul_of_nonneg_left (Δ_le hq _) (mul_nonneg (by norm_num [D]) (L_nonneg hq.le hr))
  have h₇ := ratio_cost hq hr
  have h₈ := L_mono hh (by norm_num)
  rw [Holds, Frame.retention_eq, log_mul hq.ne' (by unfold Frame.ratio; positivity), mul_assoc b,
    he]
  unfold w at *
  unfold b α L θ κ a p D at *
  linarith

end Lieb.Response
