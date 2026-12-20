/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtCountDefs
public import LeanPool.SparseCirculantTwists.Additive

/-! A version of the multiplier argument that uses a minimum in place of a convex mixture. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset

/-- Upper limit on the truncated logarithmic loss at scale `l`. -/
def cap (l : ℕ) : ℝ := 100 * ((l : ℝ) + 5) ^ 2
/-- Exponent determining the maximum allowed multiplier at scale `l`. -/
def depth (l : ℕ) : ℕ := 8 * (l + 4) ^ 2 + 16 * (l + 4)
/-- Maximum allowed multiplier at scale `l`. -/
def qmax (l : ℕ) : ℕ := 2 ^ depth l
/-- Phase margin used for dropped coordinates at scale `l`. -/
def margin (l : ℕ) : ℝ := 1 / (8 * (2 : ℝ) ^ (l + 4))
/-- Support threshold that remains within the margin after multiplication by at most `qmax l`.
-/
def cutoff (l : ℕ) : ℝ := margin l / qmax l
/-- Allowed mixing error at scale `l`. -/
def err (l : ℕ) : ℝ := 3 / (2 : ℝ) ^ (l + 4)

theorem qmax_pos (l : ℕ) : 0 < qmax l := by unfold qmax; positivity
theorem margin_pos (l : ℕ) : 0 < margin l := by unfold margin; positivity
theorem margin_small (l : ℕ) : margin l < 1 / 8 := by
  unfold margin
  have h := pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) (show 0 < l + 4 by omega)
  rw [pow_zero] at h
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
theorem cutoff_pos (l : ℕ) : 0 < cutoff l :=
  div_pos (margin_pos l) (Nat.cast_pos.mpr (qmax_pos l))
theorem cutoff_mul (l : ℕ) : cutoff l * qmax l = margin l :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (qmax_pos l).ne')
theorem cutoff_le (l : ℕ) : cutoff l ≤ margin l :=
  div_le_self (margin_pos l).le (by exact_mod_cast (qmax_pos l))
theorem qmax_mono {i l : ℕ} (h : i ≤ l) : qmax i ≤ qmax l := by
  unfold qmax depth
  gcongr

theorem margin_anti {i l : ℕ} (h : i ≤ l) : margin l ≤ margin i := by
  unfold margin
  gcongr
  norm_num

theorem loss_le {z w : ℝ} {l : ℕ} (h : cutoff l ≤ z) (hw : 4 * z ^ 2 ≤ w) :
    -Real.log w ≤ cap l := by
  have hc := cutoff_pos l
  have hw' : (cutoff l) ^ 2 ≤ w := by nlinarith
  have hh := Real.log_le_log (by positivity) hw'
  rw [Real.log_pow] at hh
  have hlog : Real.log (cutoff l) =
      -((l : ℝ) + 7 + depth l) * Real.log 2 := by
    unfold cutoff margin qmax
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by norm_num) (by positivity), Real.log_one,
      Real.log_mul (by positivity) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog] at hh
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hu : Real.log 2 ≤ 1 := by linarith
  have hd := mul_le_mul_of_nonneg_left hu (show 0 ≤ (l : ℝ) + 7 + depth l by positivity)
  have hl : 2 * ((l : ℝ) + 7 + depth l) ≤ cap l := by
    unfold depth cap
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  push_cast at hh
  linarith

theorem cap_growth (l : ℕ) : cap l ≤ cap (l + 1) := by
  unfold cap
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

theorem cap_large (l : ℕ) (hl : 20 ≤ l) : 4 * cap l ≤ (2 : ℝ) ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [cap]
  | succ l hl ih =>
    rw [pow_succ]
    unfold cap at *
    push_cast
    have h : (20 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith

theorem err_nonneg (l : ℕ) : 0 ≤ err l := by unfold err; positivity

/-- Summable error budget for comparing the contributions across scales. -/
def spare (l : ℕ) : ℝ := 1000 * ((l : ℝ) + 10) / 2 ^ l

theorem amortize (l : ℕ) :
    (cap (l + 1) - cap l) * 2 * err l + spare (l + 1) ≤ spare l := by
  unfold cap err spare
  rw [pow_add (2 : ℝ) l 4, pow_succ (2 : ℝ) l]
  push_cast
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  generalize (2 : ℝ) ^ l = x at *
  rw [mul_comm x (2 ^ 4)]
  rw [← mul_div_assoc, ← div_div, mul_comm x 2, ← div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

end Twist.RootGap
