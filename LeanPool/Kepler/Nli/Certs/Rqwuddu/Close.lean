/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.DihT2.RqwudduVerts
public import LeanPool.Kepler.Nli.Certs.Rqwuddu.EtaBranch
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-!
# Close

Kepler.Nli.Rqwuddu.Close — closure of `bank_RQWUDDU` (lane `nli-dih-t2-w1`,
Phase 2).

`bank_RQWUDDU` (`Kepler.Text.PackingAuto21/Part01.lean:824`) is

  `∀ y1 … y6, 2hminus ≤ y1 ≤ 2hplus → 2 ≤ y· ≤ √8 →`
  `dihY y1 … y6 > 0.76 ∨ eta_y y1 y2 y6 ^ 2 > 2 ∨ eta_y y1 y3 y5 ^ 2 > 2`

on `[2hminus, 2hplus] × [2, √8]⁵`.  Route (5-cell cover, the minimum one:
a 3-cell cover is mathematically false, `6d-rqwuddu-w1` §Q3):

* four monotone eta cylinders (`y6 ≥ 2.726`, `y2 ≥ 2.726`, `y5 ≥ 2.726`,
  `y3 ≥ 2.726`) discharge disjuncts 2 and 3 through the landed
  `EtaBranch.etaY_sq_gt_two_of_cell` (+ `etaY` symmetry);
* the remaining corner box `y1 ∈ [2.4635,2.6508]`,
  `y2,y3,y5,y6 ∈ [2,2.725]`, `y4 ∈ [2,√8]` discharges disjunct 1 through the
  T2 kit: `dihP_pos_corner` (32-vertex concavity chain over
  `RqwudduVerts`) + `dihXf_gt_of_dihP` at `c = 0.76`, `T0 = 0.953`.

`2·hminus ≥ 2.4635` is `Kepler.NliBanks7.hminus_ge_123175`; `2·hplus = 2.6508`
is `rfl`; `2.725² = 7.425625`, `2.726² = 7.431076`.

No `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Rqwuddu
open Kepler.Text
open Kepler.Nli.DihT2

/-- `etaY` is symmetric in its last two arguments (it is `etaX` of the squared
lengths, and `upsX` is symmetric). -/
theorem etaY_comm (a b c : ℝ) : etaY a b c = etaY a c b := by
  have hups : upsX (a * a) (b * b) (c * c) = upsX (a * a) (c * c) (b * b) := by
    unfold upsX; ring
  unfold etaY etaX
  rw [hups]
  congr 1
  ring

/-! ## The corner box: `dihP > 0` by 5-fold concavity -/

private theorem dihP_pos_x4 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8)
    (hp4 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 x5 x6)
    (hp8 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 x5 x6) :
    (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 x4 x5 x6 :=
  lt_of_lt_of_le (lt_min hp4 hp8)
    (dihP_concave_4 ((953 / 1000) ^ 2) x1 x2 x3 x5 x6 (by norm_num) 4 8 x4 (by norm_num)
      (by norm_num)
      h4 h4h)

private theorem dihP_pos_x6x4 {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : 0 ≤ x1) (hx3 : 0 ≤ x3)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8) (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 7.431076)
    (h44 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 x5 4)
    (h84 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 x5 4)
    (h4x : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 x5 7.431076)
    (h8x : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 x5 7.431076) :
    (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 x4 x5 x6 :=
  lt_of_lt_of_le (lt_min (dihP_pos_x4 h4 h4h h44 h84) (dihP_pos_x4 h4 h4h h4x h8x))
    (dihP_concave_6 ((953 / 1000) ^ 2) x1 x2 x3 x4 x5 (by norm_num) hx1 hx3 4 7.431076 x6
      (by norm_num)
      (by norm_num) h6 h6h)

private theorem dihP_pos_x5x6x4 {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 7.431076)
    (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 7.431076)
    (h444 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 4 4)
    (h844 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 4 4)
    (h44x : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 4 7.431076)
    (h84x : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 4 7.431076)
    (h4x4 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 7.431076 4)
    (h8x4 : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 7.431076 4)
    (h4xx : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 4 7.431076 7.431076)
    (h8xx : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 8 7.431076 7.431076) :
    (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 x4 x5 x6 :=
  lt_of_lt_of_le
    (lt_min (dihP_pos_x6x4 hx1 hx3 h4 h4h h6 h6h h444 h844 h44x h84x)
      (dihP_pos_x6x4 hx1 hx3 h4 h4h h6 h6h h4x4 h8x4 h4xx h8xx))
    (dihP_concave_5 ((953 / 1000) ^ 2) x1 x2 x3 x4 x6 (by norm_num) hx1 hx2 4 7.431076 x5
      (by norm_num)
      (by norm_num) h5 h5h)

/-- `dihP (0.953)² > 0` on `x1 ∈ [6.06883225, 7.02674064]`,
`x2,x3,x5,x6 ∈ [4, 7.431076]`, `x4 ∈ [4, 8]` (the x-image of the RQWUDDU
corner box), by the 32-entry vertex table plus concavity in
`x2, x3, x5, x6, x4`. -/
theorem dihP_pos_corner (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : (6.06883225 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2 : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 7.431076)
    (h3 : (4 : ℝ) ≤ x3) (h3h : x3 ≤ 7.431076)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 7.431076)
    (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 7.431076) :
    (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 x2 x3 x4 x5 x6 := by
  have hx1 : 0 ≤ x1 := by linarith
  have hL : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 4 x3 x4 x5 x6 := by
    refine lt_of_lt_of_le (lt_min ?_ ?_)
      (dihP_concave_3 ((953 / 1000) ^ 2) x1 4 x4 x5 x6 (by norm_num) hx1 (by linarith) 4 7.431076 x3
        (by norm_num) (by norm_num) h3 h3h)
    · exact dihP_pos_x5x6x4 hx1 (by norm_num) (by norm_num) h4 h4h h5 h5h h6 h6h
        (line_44444 x1 h1l h1h) (line_44844 x1 h1l h1h) (line_4444x x1 h1l h1h) (line_4484x x1 h1l
          h1h)
        (line_444x4 x1 h1l h1h) (line_448x4 x1 h1l h1h) (line_444xx x1 h1l h1h) (line_448xx x1 h1l
          h1h)
    · exact dihP_pos_x5x6x4 hx1 (by norm_num) (by norm_num) h4 h4h h5 h5h h6 h6h
        (line_4x444 x1 h1l h1h) (line_4x844 x1 h1l h1h) (line_4x44x x1 h1l h1h) (line_4x84x x1 h1l
          h1h)
        (line_4x4x4 x1 h1l h1h) (line_4x8x4 x1 h1l h1h) (line_4x4xx x1 h1l h1h) (line_4x8xx x1 h1l
          h1h)
  have hR : (0 : ℝ) < dihP ((953 / 1000) ^ 2) x1 7.431076 x3 x4 x5 x6 := by
    refine lt_of_lt_of_le (lt_min ?_ ?_)
      (dihP_concave_3 ((953 / 1000) ^ 2) x1 7.431076 x4 x5 x6 (by norm_num) hx1 (by linarith)
        4 7.431076
        x3 (by norm_num) (by norm_num) h3 h3h)
    · exact dihP_pos_x5x6x4 hx1 (by norm_num) (by norm_num) h4 h4h h5 h5h h6 h6h
        (line_x4444 x1 h1l h1h) (line_x4844 x1 h1l h1h) (line_x444x x1 h1l h1h) (line_x484x x1 h1l
          h1h)
        (line_x44x4 x1 h1l h1h) (line_x48x4 x1 h1l h1h) (line_x44xx x1 h1l h1h) (line_x48xx x1 h1l
          h1h)
    · exact dihP_pos_x5x6x4 hx1 (by norm_num) (by norm_num) h4 h4h h5 h5h h6 h6h
        (line_xx444 x1 h1l h1h) (line_xx844 x1 h1l h1h) (line_xx44x x1 h1l h1h) (line_xx84x x1 h1l
          h1h)
        (line_xx4x4 x1 h1l h1h) (line_xx8x4 x1 h1l h1h) (line_xx4xx x1 h1l h1h) (line_xx8xx x1 h1l
          h1h)
  exact lt_of_lt_of_le (lt_min hL hR)
    (dihP_concave_2 ((953 / 1000) ^ 2) x1 x3 x4 x5 x6 (by norm_num) hx1 (by linarith) 4 7.431076 x2
      (by norm_num) (by norm_num) h2 h2h)

/-! ## Transport to y-space and the bank -/

/-- `dihY > 0.76` on the corner box. -/
theorem dihY_gt_corner {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (h2 : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2.726)
    (h3 : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2.726)
    (h4 : (2 : ℝ) ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5 : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2.726)
    (h6 : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2.726) :
    (0.76 : ℝ) < dihY y1 y2 y3 y4 y5 y6 := by
  have hx1l : (6.06883225 : ℝ) ≤ y1 * y1 := by nlinarith
  have hx1h : y1 * y1 ≤ 7.02674064 := by nlinarith
  have hx2 : (4 : ℝ) ≤ y2 * y2 := Kepler.NliBanks3.sq_ge_4 y2 h2
  have hx2h : y2 * y2 ≤ 7.431076 := by nlinarith
  have hx3 : (4 : ℝ) ≤ y3 * y3 := Kepler.NliBanks3.sq_ge_4 y3 h3
  have hx3h : y3 * y3 ≤ 7.431076 := by nlinarith
  have hx4 : (4 : ℝ) ≤ y4 * y4 := Kepler.NliBanks3.sq_ge_4 y4 h4
  have hx4h : y4 * y4 ≤ 8 := Kepler.NliBanks3.sq_le_8 y4 (by linarith) h4h
  have hx5 : (4 : ℝ) ≤ y5 * y5 := Kepler.NliBanks3.sq_ge_4 y5 h5
  have hx5h : y5 * y5 ≤ 7.431076 := by nlinarith
  have hx6 : (4 : ℝ) ≤ y6 * y6 := Kepler.NliBanks3.sq_ge_4 y6 h6
  have hx6h : y6 * y6 ≤ 7.431076 := by nlinarith
  have hΔ : (0 : ℝ) < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have h50 := Kepler.NliBanks5.dX_box_ge_wide (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6) (by linarith) hx1h hx2 (by linarith) hx3 (by linarith)
      hx4 hx4h hx5 (by linarith) hx6 (by linarith)
    linarith
  have hP : (0 : ℝ) < dihP ((953 / 1000) ^ 2) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
      (y5 * y5) (y6 * y6) :=
    dihP_pos_corner _ _ _ _ _ _ hx1l hx1h hx2 hx2h hx3 hx3h hx4 hx4h hx5 hx5h hx6 hx6h
  have := dihXf_gt_of_dihP (c := 0.76) (T0 := (953/1000 : ℝ)) (by norm_num)
    (by linarith [Real.pi_gt_three])
    (lt_of_lt_of_le tan076_lt (by norm_num) : Real.tan 0.76 < (953/1000 : ℝ))
    (by nlinarith) hΔ hP
  unfold dihY
  exact this

/-- **`nliRestRQWUDDU`, closed.**  `bank_RQWUDDU` holds. -/
theorem rqwudduClosed : bankRQWUDDU := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm : (1.23175 : ℝ) ≤ hminus := Kepler.NliBanks7.hminus_ge_123175
  have hy1l : (2.4635 : ℝ) ≤ y1 := by linarith
  have hph : (2 : ℝ) * hplus = 2.6508 := by rw [hplus]; norm_num
  have hy1h : y1 ≤ 2.6508 := by linarith
  by_cases hA : (2.726 : ℝ) ≤ y6
  · refine Or.inr (Or.inl ?_)
    have h := etaY_sq_gt_two_of_cell (y1 := y1) (ya := y2) (yb := y6) hy1l hy1h h2l h2h hA h6h
    unfold etaAtEdgeLengths
    linarith
  · push Not at hA
    by_cases hB : (2.726 : ℝ) ≤ y2
    · refine Or.inr (Or.inl ?_)
      have h := etaY_sq_gt_two_of_cell (y1 := y1) (ya := y6) (yb := y2) hy1l hy1h h6l h6h hB h2h
      unfold etaAtEdgeLengths
      rw [etaY_comm y1 y2 y6]
      linarith
    · push Not at hB
      by_cases hC : (2.726 : ℝ) ≤ y5
      · refine Or.inr (Or.inr ?_)
        have h := etaY_sq_gt_two_of_cell (y1 := y1) (ya := y3) (yb := y5) hy1l hy1h h3l h3h hC h5h
        unfold etaAtEdgeLengths
        linarith
      · push Not at hC
        by_cases hD : (2.726 : ℝ) ≤ y3
        · refine Or.inr (Or.inr ?_)
          have h := etaY_sq_gt_two_of_cell (y1 := y1) (ya := y5) (yb := y3) hy1l hy1h h5l h5h hD h3h
          unfold etaAtEdgeLengths
          rw [etaY_comm y1 y3 y5]
          linarith
        · push Not at hD
          exact Or.inl (dihY_gt_corner hy1l hy1h h2l (by linarith) h3l (by linarith)
            h4l h4h h5l (by linarith) h6l (by linarith))

end Kepler.Nli.Rqwuddu
