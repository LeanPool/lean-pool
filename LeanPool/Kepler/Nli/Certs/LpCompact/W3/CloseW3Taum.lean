/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3Taum78Face
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3Taum54Face

/-!
# Close W3Taum

Wave W3 Taum final closures (`nliLp_5451229371`, `nliLp_7863247282`, `nliLp_4840774900`).
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W3

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_058 lpIneqStatement_060 lpIneqStatement_061)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W2
open Filter
open scoped Topology BigOperators


/-! ## 5. Final Wave W3 Taum Closures (`7863247282`, `5451229371`, `4840774900`) -/

theorem lpW3_7863247282 : lpIneqStatement_058 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf3 : (3.0 : ℝ) = 3 := (by norm_num); have hf4 : (0.053 : ℝ) = 53 / 1000 := by norm_num
  have hf5 : (2.75 : ℝ) = 11 / 4 := (by norm_num); have hf6 : (0.12 : ℝ) = 3 / 25 := by norm_num
  have hf7 : (0.14132 : ℝ) = 3533 / 25000 := (by norm_num); have hf8 : (0.328 : ℝ) = 41 / 125 := by
    norm_num
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hmin := taum_min_at_endpoints_of_mu (cLin := (583 / 8000 : ℝ)) (y1 := y1) (y2 := y2) (y3 :=
    y3) (y5 := y5) (y6 := y6)
    (a := sqrt8) (b := 3) (y4 := y4) (by linarith) (by linarith) (by linarith) sqrt8_pos
    (fun q hq => deltaY_pos_252_30_4 hy1 hy2 hy3 ⟨by linarith [hq.1, lo5_le_sqrt8], hq.2⟩ hy5 hy6)
    (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1, lo5_le_sqrt8])
      (by linarith [hq.2]) (by linarith [hq.1, lo5_le_sqrt8]) (by linarith [hq.1, lo5_le_sqrt8]))
    (fun q hq => c3_mu_nonneg_of_pos_c (by norm_num) hy1 hy2 hy3 ⟨le_trans lo5_le_sqrt8 (le_of_lt
      hq.1), le_of_lt hq.2⟩ hy5 hy6)
    hy4
  have hL : 0 < F78s8 y1 y2 y3 sqrt8 y5 y6 := F78s8_pos_at_sqrt8 hy1 hy2 hy3 hy5 hy6
  have hR : 0 < F54 y1 y2 y3 3 y5 y6 := F54_pos_at_3 hy1 hy2 hy3 hy5 hy6
  unfold F78s8 at hL; unfold F54 at hR
  have hs8h := sqrt8_le_hi
  have hlo : (583 / 8000 : ℝ) * sqrt8 + (3 / 25 : ℝ) +
      (3533 / 25000 : ℝ) * (y1 + y2 / 2 + y3 / 2 - 4) + (381 / 1000 : ℝ) * (y5 + y6 - 4) <
      min (taum y1 y2 y3 sqrt8 y5 y6 + (583 / 8000 : ℝ) * sqrt8) (taum y1 y2 y3 3 y5 y6 + (583 /
        8000 : ℝ) * 3) :=
    lt_min (by linarith) (by linarith [hy5.2, hy6.2, hs8h])
  linarith

end Kepler.Nli.LpCompact.W3
