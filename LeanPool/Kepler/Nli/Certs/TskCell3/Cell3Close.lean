/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.TskCell3.Cell3Sound
public import LeanPool.Kepler.Nli.Certs.TskCell3.Shards.Cell3Certs
public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW0

/-!
# Cell3Close

Kepler.Nli.TskCell3.Cell3Close — Unconditional True-Standard-Three Closure of
`nliCell3QZECFICwt0sqrt8` (10 `FlatCoreV2` `2^-56` `SI` `matan` leaves) and `nliCell3QZECFICwt2A`
(27 leaves).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def)
open Kepler.Nli.Tier1Diet.W64b5b (checkWt2ATreeFlat56_sound)
open Kepler.Nli.RestCompact.SharedW0 (two_hminus_lo_rat two_hminus_hi_rat two_h0_rat two_hplus_rat
  sqrt8_le_rat)
open Kepler.Nli.TskCell3.Shards


private theorem c3_mem_box {b : CBox6} {y4 y5 y6 : ℝ}
    (h0l : (qrToQ (b.lo 0) : ℝ) = 1) (h0h : (qrToQ (b.hi 0) : ℝ) = 1)
    (h1l : (qrToQ (b.lo 1) : ℝ) = 1) (h1h : (qrToQ (b.hi 1) : ℝ) = 1)
    (h2l : (qrToQ (b.lo 2) : ℝ) = 1) (h2h : (qrToQ (b.hi 2) : ℝ) = 1)
    (h3l : (qrToQ (b.lo 3) : ℝ) ≤ y4) (h3h : y4 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4l : (qrToQ (b.lo 4) : ℝ) ≤ y5) (h4h : y5 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5l : (qrToQ (b.lo 5) : ℝ) ≤ y6) (h5h : y6 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem (vec6 1 1 1 y4 y5 y6) := by
  intro i
  fin_cases i
  · exact ⟨by change (qrToQ (b.lo 0) : ℝ) ≤ 1; linarith, by change 1 ≤ (qrToQ (b.hi 0) : ℝ);
    linarith⟩
  · exact ⟨by change (qrToQ (b.lo 1) : ℝ) ≤ 1; linarith, by change 1 ≤ (qrToQ (b.hi 1) : ℝ);
    linarith⟩
  · exact ⟨by change (qrToQ (b.lo 2) : ℝ) ≤ 1; linarith, by change 1 ≤ (qrToQ (b.hi 2) : ℝ);
    linarith⟩
  · exact ⟨h3l, h3h⟩
  · exact ⟨h4l, h4h⟩
  · exact ⟨h5l, h5h⟩

/-- **10-leaf `FlatCoreV2` `2^-56` `SI` `matan` closure of `bank_QZECFICwt0sqrt8`**. -/
theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  left
  have hhp := two_hplus_rat
  have hhm := two_hminus_hi_rat
  have hs8 := sqrt8_le_rat
  have hcert := checkWt2ATreeFlat56_sound false true false tree_wt0sqrt8
    [(⟨4, by decide⟩, ⟨5, by decide⟩)] box_wt0sqrt8 ok_wt0sqrt8
  have hmem_of : ∀ a b : ℝ, 2 ≤ a → a ≤ 2 * hminus → 2 ≤ b → b ≤ 2 * hminus →
      (tBox box_wt0sqrt8).mem (vec6 1 1 1 y4 a b) := fun a b ha ha' hb hb' =>
    c3_mem_box
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]) (by simp [box_wt0sqrt8, vec6, qrToQ_def])
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]) (by simp [box_wt0sqrt8, vec6, qrToQ_def])
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]) (by simp [box_wt0sqrt8, vec6, qrToQ_def])
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; linarith)
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; linarith)
      (by simp [box_wt0sqrt8, vec6, qrToQ_def]; norm_num; linarith)
  have hwt : 0 < wt2ATargetFun false true false (vec6 1 1 1 y4 y5 y6) := by
    rcases le_total y5 y6 with h56 | h65
    · rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith) (by
      simp [vec6]; linarith)]
      simpa [vec6] using hcert (vec6 1 1 1 y4 y5 y6) (hmem_of y5 y6 h5l h5h h6l h6h)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h56)
    · have hswap := wt2ATargetFun_swap45 false (vec6 1 1 1 y4 y5 y6)
        (by simp [vec6]; linarith) (by simp [vec6]; linarith) (by simp [vec6]; linarith)
      have hpos' : 0 < wt2ATargetFun false true false (vec6 1 1 1 y4 y6 y5) := by
        rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith)
          (by simp [vec6]; linarith)]
        simpa [vec6] using hcert (vec6 1 1 1 y4 y6 y5) (hmem_of y6 y5 h6l h6h h5l h5h)
          (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h65)
      simpa [vec6] using hswap ▸ hpos'
  have hign : yOfX (gamma3fXDivSqrtdelta 0 1 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 =
      yOfX (gamma3fXDivSqrtdelta 0 1 1) y1 y2 y3 y4 y5 y6 := rfl
  unfold wt2ATargetFun at hwt
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, vec6] at hwt
  rwa [hign] at hwt

private theorem wt2A_from_target {y4 y5 y6 : ℝ} {m4 m5 : Bool}
    (hm4 : h0cut y4 = if m4 then 1 else 0) (hm5 : h0cut y5 = if m5 then 1 else 0)
    (hpos : 0 < wt2ATargetFun m4 m5 true (vec6 1 1 1 y4 y5 y6)) :
    yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
      (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / 2 >
    0.008 * yOfX dih4XDivSqrtdeltaPosbranch
      (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
  unfold wt2ATargetFun at hpos
  simp only [↓reduceIte, vec6] at hpos
  rw [hm4, hm5]
  linarith

/-- **27-leaf `FlatCoreV2` `2^-56` `SI` `matan` closure of `bank_QZECFICwt2A`**. -/
theorem nliCell3QZECFICwt2A : bank_QZECFICwt2A := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  obtain rfl : y1 = Real.sqrt 2 := le_antisymm h1h h1l
  obtain rfl : y2 = Real.sqrt 2 := le_antisymm h2h h2l
  obtain rfl : y3 = Real.sqrt 2 := le_antisymm h3h h3l
  have hmlo := two_hminus_lo_rat
  have hmhi := two_hminus_hi_rat
  have hh0 := two_h0_rat
  have hs8 : 2 * hminus ≤ Real.sqrt 8 := by
    have : (15397 / 6250 : ℝ) < Real.sqrt 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15397 / 6250)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h6s8 : y6 ≤ Real.sqrt 8 := le_trans h6h hs8
  by_cases hc4 : y4 ≤ 2 * h0 <;> by_cases hc5 : y5 ≤ 2 * h0
  · -- Case (1, 1): [4927/2000, 63/25]^2 × [2, 15397/6250] (2 leaves)
    left
    have hcert := checkWt2ATreeFlat56_sound true true true tree_wt2A_11 [] box_wt2A_11 ok_wt2A_11
    have hmem := c3_mem_box (b := box_wt2A_11) (y4 := y4) (y5 := y5) (y6 := y6)
      (by simp [box_wt2A_11, vec6, qrToQ_def]) (by simp [box_wt2A_11, vec6, qrToQ_def])
      (by simp [box_wt2A_11, vec6, qrToQ_def]) (by simp [box_wt2A_11, vec6, qrToQ_def])
      (by simp [box_wt2A_11, vec6, qrToQ_def]) (by simp [box_wt2A_11, vec6, qrToQ_def])
      (by simp [box_wt2A_11, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt2A_11, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt2A_11, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt2A_11, vec6, qrToQ_def]; norm_num; linarith)
      (by simp [box_wt2A_11, vec6, qrToQ_def]; linarith)
      (by simp [box_wt2A_11, vec6, qrToQ_def]; norm_num; linarith)
    refine wt2A_from_target (m4 := true) (m5 := true) (by simp [h0cut, hc4]) (by simp [h0cut, hc5])
      ?_
    rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith) (by
      simp [vec6]; linarith)]
    simpa [vec6] using hcert (vec6 1 1 1 y4 y5 y6) hmem (fun _ h => nomatch h)
  · -- Case (1, 0): corner cuts y5 ≥ 273/100 or y6 ≥ 59/25, else 4-leaf Flat56 tree
    by_cases h5cut : (273 / 100 : ℝ) ≤ y5
    · right
      exact eta_y_sq_gt2_of_corner (c4 := 4927 / 2000) (c5 := 273 / 100) (c6 := 2)
        (by norm_num) (by linarith) h4h (by norm_num) h5cut h5h (by norm_num) h6l h6s8
        (by unfold upsX; norm_num)
    · by_cases h6cut : (59 / 25 : ℝ) ≤ y6
      · right
        exact eta_y_sq_gt2_of_corner (c4 := 4927 / 2000) (c5 := 63 / 25) (c6 := 59 / 25)
          (by norm_num) (by linarith) h4h (by norm_num) (by linarith) h5h (by norm_num) h6cut h6s8
          (by unfold upsX; norm_num)
      · left
        have hcert := checkWt2ATreeFlat56_sound true false true tree_wt2A_10 [] box_wt2A_10
          ok_wt2A_10
        have hmem := c3_mem_box (b := box_wt2A_10) (y4 := y4) (y5 := y5) (y6 := y6)
          (by simp [box_wt2A_10, vec6, qrToQ_def]) (by simp [box_wt2A_10, vec6, qrToQ_def])
          (by simp [box_wt2A_10, vec6, qrToQ_def]) (by simp [box_wt2A_10, vec6, qrToQ_def])
          (by simp [box_wt2A_10, vec6, qrToQ_def]) (by simp [box_wt2A_10, vec6, qrToQ_def])
          (by simp [box_wt2A_10, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_10, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_10, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_10, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_10, vec6, qrToQ_def]; linarith)
          (by simp [box_wt2A_10, vec6, qrToQ_def]; norm_num; linarith)
        refine wt2A_from_target (m4 := true) (m5 := false) (by simp [h0cut, hc4]) (by simp [h0cut,
          hc5]) ?_
        rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith)
          (by simp [vec6]; linarith)]
        simpa [vec6] using hcert (vec6 1 1 1 y4 y5 y6) hmem (fun _ h => nomatch h)
  · -- Case (0, 1): corner cuts y4 ≥ 273/100 or y6 ≥ 59/25, else 9-leaf Flat56 tree
    by_cases h4cut : (273 / 100 : ℝ) ≤ y4
    · right
      exact eta_y_sq_gt2_of_corner (c4 := 273 / 100) (c5 := 4927 / 2000) (c6 := 2)
        (by norm_num) h4cut h4h (by norm_num) (by linarith) h5h (by norm_num) h6l h6s8
        (by unfold upsX; norm_num)
    · by_cases h6cut : (59 / 25 : ℝ) ≤ y6
      · right
        exact eta_y_sq_gt2_of_corner (c4 := 63 / 25) (c5 := 4927 / 2000) (c6 := 59 / 25)
          (by norm_num) (by linarith) h4h (by norm_num) (by linarith) h5h (by norm_num) h6cut h6s8
          (by unfold upsX; norm_num)
      · left
        have hcert := checkWt2ATreeFlat56_sound false true true tree_wt2A_01 [] box_wt2A_01
          ok_wt2A_01
        have hmem := c3_mem_box (b := box_wt2A_01) (y4 := y4) (y5 := y5) (y6 := y6)
          (by simp [box_wt2A_01, vec6, qrToQ_def]) (by simp [box_wt2A_01, vec6, qrToQ_def])
          (by simp [box_wt2A_01, vec6, qrToQ_def]) (by simp [box_wt2A_01, vec6, qrToQ_def])
          (by simp [box_wt2A_01, vec6, qrToQ_def]) (by simp [box_wt2A_01, vec6, qrToQ_def])
          (by simp [box_wt2A_01, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_01, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_01, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_01, vec6, qrToQ_def]; norm_num; linarith)
          (by simp [box_wt2A_01, vec6, qrToQ_def]; linarith)
          (by simp [box_wt2A_01, vec6, qrToQ_def]; norm_num; linarith)
        refine wt2A_from_target (m4 := false) (m5 := true) (by simp [h0cut, hc4]) (by simp [h0cut,
          hc5]) ?_
        rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith)
          (by simp [vec6]; linarith)]
        simpa [vec6] using hcert (vec6 1 1 1 y4 y5 y6) hmem (fun _ h => nomatch h)
  · -- Case (0, 0): corner cuts y4 ≥ 27/10 or y5 ≥ 27/10 or y6 ≥ 229/100, else 12-leaf Flat56 tree
    by_cases h4cut : (27 / 10 : ℝ) ≤ y4
    · right
      exact eta_y_sq_gt2_of_corner (c4 := 27 / 10) (c5 := 63 / 25) (c6 := 2)
        (by norm_num) h4cut h4h (by norm_num) (by linarith) h5h (by norm_num) h6l h6s8
        (by unfold upsX; norm_num)
    · by_cases h5cut : (27 / 10 : ℝ) ≤ y5
      · right
        exact eta_y_sq_gt2_of_corner (c4 := 63 / 25) (c5 := 27 / 10) (c6 := 2)
          (by norm_num) (by linarith) h4h (by norm_num) h5cut h5h (by norm_num) h6l h6s8
          (by unfold upsX; norm_num)
      · by_cases h6cut : (229 / 100 : ℝ) ≤ y6
        · right
          exact eta_y_sq_gt2_of_corner (c4 := 63 / 25) (c5 := 63 / 25) (c6 := 229 / 100)
            (by norm_num) (by linarith) h4h (by norm_num) (by linarith) h5h (by norm_num) h6cut h6s8
            (by unfold upsX; norm_num)
        · left
          have hcert := checkWt2ATreeFlat56_sound false false true tree_wt2A_00 [] box_wt2A_00
            ok_wt2A_00
          have hmem := c3_mem_box (b := box_wt2A_00) (y4 := y4) (y5 := y5) (y6 := y6)
            (by simp [box_wt2A_00, vec6, qrToQ_def]) (by simp [box_wt2A_00, vec6, qrToQ_def])
            (by simp [box_wt2A_00, vec6, qrToQ_def]) (by simp [box_wt2A_00, vec6, qrToQ_def])
            (by simp [box_wt2A_00, vec6, qrToQ_def]) (by simp [box_wt2A_00, vec6, qrToQ_def])
            (by simp [box_wt2A_00, vec6, qrToQ_def]; norm_num; linarith)
            (by simp [box_wt2A_00, vec6, qrToQ_def]; norm_num; linarith)
            (by simp [box_wt2A_00, vec6, qrToQ_def]; norm_num; linarith)
            (by simp [box_wt2A_00, vec6, qrToQ_def]; norm_num; linarith)
            (by simp [box_wt2A_00, vec6, qrToQ_def]; linarith)
            (by simp [box_wt2A_00, vec6, qrToQ_def]; norm_num; linarith)
          refine wt2A_from_target (m4 := false) (m5 := false) (by simp [h0cut, hc4]) (by simp
            [h0cut, hc5]) ?_
          rw [wt2ATargetFun_eq_wt2ATargetFun3d (by simp [vec6]; linarith) (by simp [vec6]; linarith)
            (by simp [vec6]; linarith)]
          simpa [vec6] using hcert (vec6 1 1 1 y4 y5 y6) hmem (fun _ h => nomatch h)

end Kepler.Nli.TskCell3
