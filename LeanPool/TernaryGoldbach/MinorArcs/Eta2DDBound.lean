/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart01
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart02
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart03
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart04
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart05
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart06
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart07
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart08
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart09
public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDGridNegativePart10

public import LeanPool.TernaryGoldbach.MinorArcs.Eta2DDTaylor

/-!
# [H, Lemma B.1.2, (B.6)] with constant `32`: `‖(2πt)² η̂₂(t)‖ ≤ 32` for all `t ≥ 0`

[H] proves `|η̂₂''|_∞ ≤ 31.521` with an interval-arithmetic computation for `|t| < 655`.
The proof below obtains the constant `32` with kernel-checked bounds:
* `t ≥ 2` (`norm_eta2DD_ge_two`): the expansion `eta2DD t = F(e(−t/4), 1/(2πt)) + O*(6120/(2πt)³)`
  and a kernel-checked bound `‖F(z, w)‖ + 6120w³ ≤ 32` for `‖z‖ = 1`, `0 ≤ w ≤ 2/25`
  (`Eta2DDExpand.lean`);
* `0 ≤ t ≤ 2` (`norm_eta2DD_le_two`): Taylor polynomials of degree `< 50` in `x = 2πt` and a
  kernel-checked bisection of `[0, 12.6]` (`Eta2DDTaylor.lean`).

The true maximum is `31.52065` at `t ≈ 17.415`; the margin in the second region is about `0.47`.
-/

@[expose] public section

open Real Complex

namespace TernaryGoldbach.MinorArcs

private theorem chk_cover_m {depth : ℕ} {s m0 m1 w0 w1 : ℚ}
    (hsplit : LwQ w1 * (w1 - w0) / 2 ≤ LzQ w1 * (m1 - m0))
    (hleft : chk depth s m0 ((m0 + m1) / 2) w0 w1 = true)
    (hright : chk depth s ((m0 + m1) / 2) m1 w0 w1 = true) :
    chk (depth + 1) s m0 m1 w0 w1 = true := by
  rw [chk, ite_eq_left hsplit, hleft, hright]
  simp only [Bool.and_self, Bool.or_true]

theorem gridB_pos : chk 12 1 (-1) 1 0 (2 / 25) = true := by decide +kernel

private theorem chk_cover_w {depth : ℕ} {s m0 m1 w0 w1 : ℚ}
    (hsplit : ¬ LwQ w1 * (w1 - w0) / 2 ≤ LzQ w1 * (m1 - m0))
    (hleft : chk depth s m0 m1 w0 ((w0 + w1) / 2) = true)
    (hright : chk depth s m0 m1 ((w0 + w1) / 2) w1 = true) :
    chk (depth + 1) s m0 m1 w0 w1 = true := by
  rw [chk, ite_eq_right hsplit, hleft, hright]
  simp only [Bool.and_self, Bool.or_true]

private theorem gridB_negative_left : chk 19 (-1) (-1) 0 0 (2 / 25) = true := by
  have checkedLLRRR : chk 15 (-1) (-5 / 8) (-1 / 2) (1 / 25) (2 / 25) = true := by
    have hmid : (((-5 / 8) : ℚ) + (-1 / 2)) / 2 = (-9 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LLRRRL
    · rw [hmid]
      exact gridB_negative_LLRRRR
  have checkedLLRR : chk 16 (-1) (-5 / 8) (-1 / 2) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LLRRL
    · rw [hmid]
      exact checkedLLRRR
  have checkedLLR : chk 17 (-1) (-3 / 4) (-1 / 2) 0 (2 / 25) = true := by
    have hmid : (((-3 / 4) : ℚ) + (-1 / 2)) / 2 = (-5 / 8) := by norm_num
    apply chk_cover_m (depth := 16) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LLRL
    · rw [hmid]
      exact checkedLLRR
  have checkedLL : chk 18 (-1) (-1) (-1 / 2) 0 (2 / 25) = true := by
    have hmid : (((-1) : ℚ) + (-1 / 2)) / 2 = (-3 / 4) := by norm_num
    apply chk_cover_m (depth := 17) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LLL
    · rw [hmid]
      exact checkedLLR
  have checkedLRLLL : chk 15 (-1) (-1 / 2) (-3 / 8) 0 (1 / 25) = true := by
    have hmid : (((-1 / 2) : ℚ) + (-3 / 8)) / 2 = (-7 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LRLLLL
    · rw [hmid]
      exact gridB_negative_LRLLLR
  have checkedLRLLR : chk 15 (-1) (-1 / 2) (-3 / 8) (1 / 25) (2 / 25) = true := by
    have hmid : (((-1 / 2) : ℚ) + (-3 / 8)) / 2 = (-7 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LRLLRL
    · rw [hmid]
      exact gridB_negative_LRLLRR
  have checkedLRLL : chk 16 (-1) (-1 / 2) (-3 / 8) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedLRLLL
    · rw [hmid]
      exact checkedLRLLR
  have checkedLRLR : chk 16 (-1) (-3 / 8) (-1 / 4) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_LRLRL
    · rw [hmid]
      exact gridB_negative_LRLRR
  have checkedLRL : chk 17 (-1) (-1 / 2) (-1 / 4) 0 (2 / 25) = true := by
    have hmid : (((-1 / 2) : ℚ) + (-1 / 4)) / 2 = (-3 / 8) := by norm_num
    apply chk_cover_m (depth := 16) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedLRLL
    · rw [hmid]
      exact checkedLRLR
  have checkedLR : chk 18 (-1) (-1 / 2) 0 0 (2 / 25) = true := by
    have hmid : (((-1 / 2) : ℚ) + 0) / 2 = (-1 / 4) := by norm_num
    apply chk_cover_m (depth := 17) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedLRL
    · rw [hmid]
      exact gridB_negative_LRR
  have checkedL : chk 19 (-1) (-1) 0 0 (2 / 25) = true := by
    have hmid : (((-1) : ℚ) + 0) / 2 = (-1 / 2) := by norm_num
    apply chk_cover_m (depth := 18) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedLL
    · rw [hmid]
      exact checkedLR
  exact checkedL

private theorem gridB_negative_right : chk 19 (-1) 0 1 0 (2 / 25) = true := by
  have checkedRLRL : chk 16 (-1) (1 / 4) (3 / 8) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLRLL
    · rw [hmid]
      exact gridB_negative_RLRLR
  have checkedRLRRLR : chk 14 (-1) (7 / 16) (1 / 2) 0 (1 / 25) = true := by
    have hmid : (((7 / 16) : ℚ) + (1 / 2)) / 2 = (15 / 32) := by norm_num
    apply chk_cover_m (depth := 13) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLRRLRL
    · rw [hmid]
      exact gridB_negative_RLRRLRR
  have checkedRLRRL : chk 15 (-1) (3 / 8) (1 / 2) 0 (1 / 25) = true := by
    have hmid : (((3 / 8) : ℚ) + (1 / 2)) / 2 = (7 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLRRLL
    · rw [hmid]
      exact checkedRLRRLR
  have checkedRLRRRR : chk 14 (-1) (7 / 16) (1 / 2) (1 / 25) (2 / 25) = true := by
    have hmid : (((1 / 25) : ℚ) + (2 / 25)) / 2 = (3 / 50) := by norm_num
    apply chk_cover_w (depth := 13) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLRRRRL
    · rw [hmid]
      exact gridB_negative_RLRRRRR
  have checkedRLRRR : chk 15 (-1) (3 / 8) (1 / 2) (1 / 25) (2 / 25) = true := by
    have hmid : (((3 / 8) : ℚ) + (1 / 2)) / 2 = (7 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLRRRL
    · rw [hmid]
      exact checkedRLRRRR
  have checkedRLRR : chk 16 (-1) (3 / 8) (1 / 2) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRLRRL
    · rw [hmid]
      exact checkedRLRRR
  have checkedRLR : chk 17 (-1) (1 / 4) (1 / 2) 0 (2 / 25) = true := by
    have hmid : (((1 / 4) : ℚ) + (1 / 2)) / 2 = (3 / 8) := by norm_num
    apply chk_cover_m (depth := 16) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRLRL
    · rw [hmid]
      exact checkedRLRR
  have checkedRL : chk 18 (-1) 0 (1 / 2) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (1 / 2)) / 2 = (1 / 4) := by norm_num
    apply chk_cover_m (depth := 17) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RLL
    · rw [hmid]
      exact checkedRLR
  have checkedRRLLLL : chk 14 (-1) (1 / 2) (9 / 16) 0 (1 / 25) = true := by
    have hmid : (((1 / 2) : ℚ) + (9 / 16)) / 2 = (17 / 32) := by norm_num
    apply chk_cover_m (depth := 13) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RRLLLLL
    · rw [hmid]
      exact gridB_negative_RRLLLLR
  have checkedRRLLL : chk 15 (-1) (1 / 2) (5 / 8) 0 (1 / 25) = true := by
    have hmid : (((1 / 2) : ℚ) + (5 / 8)) / 2 = (9 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRRLLLL
    · rw [hmid]
      exact gridB_negative_RRLLLR
  have checkedRRLLRL : chk 14 (-1) (1 / 2) (9 / 16) (1 / 25) (2 / 25) = true := by
    have hmid : (((1 / 25) : ℚ) + (2 / 25)) / 2 = (3 / 50) := by norm_num
    apply chk_cover_w (depth := 13) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RRLLRLL
    · rw [hmid]
      exact gridB_negative_RRLLRLR
  have checkedRRLLRR : chk 14 (-1) (9 / 16) (5 / 8) (1 / 25) (2 / 25) = true := by
    have hmid : (((1 / 25) : ℚ) + (2 / 25)) / 2 = (3 / 50) := by norm_num
    apply chk_cover_w (depth := 13) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RRLLRRL
    · rw [hmid]
      exact gridB_negative_RRLLRRR
  have checkedRRLLR : chk 15 (-1) (1 / 2) (5 / 8) (1 / 25) (2 / 25) = true := by
    have hmid : (((1 / 2) : ℚ) + (5 / 8)) / 2 = (9 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRRLLRL
    · rw [hmid]
      exact checkedRRLLRR
  have checkedRRLL : chk 16 (-1) (1 / 2) (5 / 8) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRRLLL
    · rw [hmid]
      exact checkedRRLLR
  have checkedRRLRR : chk 15 (-1) (5 / 8) (3 / 4) (1 / 25) (2 / 25) = true := by
    have hmid : (((5 / 8) : ℚ) + (3 / 4)) / 2 = (11 / 16) := by norm_num
    apply chk_cover_m (depth := 14) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RRLRRL
    · rw [hmid]
      exact gridB_negative_RRLRRR
  have checkedRRLR : chk 16 (-1) (5 / 8) (3 / 4) 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + (2 / 25)) / 2 = (1 / 25) := by norm_num
    apply chk_cover_w (depth := 15) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact gridB_negative_RRLRL
    · rw [hmid]
      exact checkedRRLRR
  have checkedRRL : chk 17 (-1) (1 / 2) (3 / 4) 0 (2 / 25) = true := by
    have hmid : (((1 / 2) : ℚ) + (3 / 4)) / 2 = (5 / 8) := by norm_num
    apply chk_cover_m (depth := 16) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRRLL
    · rw [hmid]
      exact checkedRRLR
  have checkedRR : chk 18 (-1) (1 / 2) 1 0 (2 / 25) = true := by
    have hmid : (((1 / 2) : ℚ) + 1) / 2 = (3 / 4) := by norm_num
    apply chk_cover_m (depth := 17) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRRL
    · rw [hmid]
      exact gridB_negative_RRR
  have checkedR : chk 19 (-1) 0 1 0 (2 / 25) = true := by
    have hmid : ((0 : ℚ) + 1) / 2 = (1 / 2) := by norm_num
    apply chk_cover_m (depth := 18) (by norm_num [LwQ, LzQ])
    · rw [hmid]
      exact checkedRL
    · rw [hmid]
      exact checkedRR
  exact checkedR

theorem gridB_neg : chk 20 (-1) (-1) 1 0 (2 / 25) = true := by
  apply chk_cover_m (depth := 19) (by norm_num [LwQ, LzQ])
  · simpa only [neg_add_cancel, zero_div] using gridB_negative_left
  · simpa only [neg_add_cancel, zero_div] using gridB_negative_right

theorem gridC : chkC 10 0 Xc = true := by decide +kernel

/-- **`‖eta2DD t‖ ≤ 32` for `t ≥ 2`.** -/
theorem norm_eta2DD_ge_two {t : ℝ} (ht : 2 ≤ t) : ‖eta2DD t‖ ≤ 32 := by
  have ht0 : 0 < t := by linarith
  set w : ℝ := 1 / (2 * π * t) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 2 / 25 := by
    rw [hw, div_le_iff₀ (by positivity)]
    have := Real.pi_gt_d2
    nlinarith [mul_nonneg (sub_nonneg.2 this.le) (sub_nonneg.2 ht)]
  have hR := norm_eta2DD_sub_Fz ht0.ne'
  rw [← hw, abs_of_nonneg hw0] at hR
  obtain ⟨s, hs, m, hm, hz⟩ := exists_zm (norm_e (-(1 / 4 * t)))
  have hF : ‖Fz (e (-(1 / 4 * t))) w‖ + 6120 * w ^ 3 ≤ 32 := by
    rw [hz]
    rcases hs with rfl | rfl
    · have := chk_sound (s := 1) (Or.inl rfl) 12 (-1) 1 0 (2 / 25) le_rfl gridB_pos m w
        (by push_cast; exact hm.1) (by push_cast; exact hm.2) (by push_cast; exact hw0)
        (by push_cast; exact hw1)
      simpa using this
    · have := chk_sound (s := -1) (Or.inr rfl) 20 (-1) 1 0 (2 / 25) le_rfl gridB_neg m w
        (by push_cast; exact hm.1) (by push_cast; exact hm.2) (by push_cast; exact hw0)
        (by push_cast; exact hw1)
      simpa using this
  have := norm_sub_norm_le (eta2DD t) (Fz (e (-(1 / 4 * t))) w)
  linarith

/-- **`‖eta2DD t‖ ≤ 32` for `0 ≤ t ≤ 2`.** -/
theorem norm_eta2DD_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2) : ‖eta2DD t‖ ≤ 32 := by
  have h := chkC_sound 10 0 Xc le_rfl le_rfl gridC (2 * π * t) (by push_cast; positivity) (by
    simp only [Xc]; push_cast
    have := Real.pi_lt_d2
    nlinarith)
  have hπ : (2 * π * t) / (2 * π) = t := by field_simp
  rwa [hπ] at h

/-- **[H, (B.6)] with `32`**: `‖eta2DD t‖ ≤ 32` for all `t ≥ 0`. -/
theorem norm_eta2DD_le {t : ℝ} (ht : 0 ≤ t) : ‖eta2DD t‖ ≤ 32 := by
  rcases le_total t 2 with h | h
  · exact norm_eta2DD_le_two ht h
  · exact norm_eta2DD_ge_two h

end TernaryGoldbach.MinorArcs
