/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.LowerBound.Info
public import LeanPool.PlanarHalvingLines.LowerBound.Lemma6_1
public import LeanPool.PlanarHalvingLines.LowerBound.Leaves

/-! # The telescoping lower bound on entropy -/

@[expose] public section

namespace Halving.LowerBound

open Finset Real

theorem telescope_cost (r : ℕ → ℝ) (n : ℕ) (hr : ∀ k ≤ n, 0 < r k) (h0 : r 0 ≤ 1) :
    ∑ k ∈ range n, logb 2 (r k / r (k + 1)) ≤ -logb 2 (r n) := by
  have e : ∑ k ∈ range n, logb 2 (r k / r (k + 1)) = logb 2 (r 0) - logb 2 (r n) := by
    rw [← sum_range_sub' (fun k => logb 2 (r k)) n]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [logb_div (hr k (by omega)).ne' (hr (k + 1) (by omega)).ne']
  rw [e]
  have : logb 2 (r 0) ≤ 0 := logb_nonpos (by norm_num) (hr 0 (Nat.zero_le _)).le h0
  linarith

theorem eq5_9 (d dq C C7 W L Et Ev Ez M Dd Erf eB e5_7 e5_6 : ℝ) (hd1 : d < 1)
    (hdq : dq ≤ d) (hC : 1 ≤ C) (hC7 : 0 ≤ C7) (hW : 0 ≤ W) (hEt0 : 0 ≤ Et) (hEt : Et ≤ L)
    (hEz0 : 0 ≤ Ez) (heB : 0 ≤ eB) (he5_7 : 0 ≤ e5_7) (he5_6 : 0 ≤ e5_6)
    (hlow : dq * Et + Ev - eB ≤ Erf) (hup : Erf ≤ d * (Et + Ev + Ez) + e5_7)
    (h26 : Ez ≤ M + Dd + e5_6) (hM : M ≤ C * C7 * W) (hDd : Dd ≤ C7 * W) :
    Ev + Ez ≤ (1 + 2 / (1 - d)) * (1 + 2 * C7) *
      (C * W + (d - dq) * L + e5_6 + eB + e5_7) := by
  have hβ : 0 < 1 - d := by linarith
  set Y := C * W + (d - dq) * L + e5_6 + eB + e5_7 with hY
  have hCW : W ≤ C * W := by nlinarith
  have hdL : 0 ≤ (d - dq) * L := mul_nonneg (by linarith) (by linarith)
  have hY0 : 0 ≤ Y := by nlinarith
  have hC7W : C7 * W ≤ C7 * (C * W) := mul_le_mul_of_nonneg_left hCW hC7
  have hMe : C * C7 * W = C7 * (C * W) := by ring
  have hEz : Ez ≤ (1 + 2 * C7) * Y := by
    have : C7 * (C * W) ≤ C7 * Y := mul_le_mul_of_nonneg_left (by linarith) hC7
    nlinarith
  have hdEz : d * Ez ≤ Ez := by nlinarith
  have hdt : (d - dq) * Et ≤ (d - dq) * L := mul_le_mul_of_nonneg_left hEt (by linarith)
  have hC7Y : 0 ≤ C7 * Y := mul_nonneg hC7 hY0
  have hβv : (1 - d) * Ev ≤ 2 * (1 + 2 * C7) * Y := by nlinarith
  have hv : Ev ≤ 2 / (1 - d) * ((1 + 2 * C7) * Y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
  have e : (1 + 2 / (1 - d)) * (1 + 2 * C7) * Y = 2 / (1 - d) * ((1 + 2 * C7) * Y)
      + (1 + 2 * C7) * Y := by ring
  rw [e]; linarith

theorem eq6_5 (d dq c10 C Et Ev Ez M Hh Dd Erf Ang Vert Space e5_7 e5_6 e6_1 e6_3 e5_4 : ℝ)
    (hd : 0 ≤ d)
    (htele : Ang + Vert + Space ≤ Erf)
    (h24 : Erf ≤ d * (Et + Ev + Ez) + e5_7)
    (h26 : Ez ≤ M + Dd + e5_6)
    (h27 : M - Hh - e6_1 ≤ Space)
    (h28 : dq * Et + c10 * C * Dd - e6_3 ≤ Ang)
    (h13 : Ev - e5_4 ≤ Vert) :
    (1 - d) * M + (c10 * C - d) * Dd + (1 - d) * Ev - (d - dq) * Et
        - (e5_7 + d * e5_6 + e6_1 + e6_3 + e5_4) ≤ Hh := by
  have := mul_le_mul_of_nonneg_left h26 hd
  nlinarith

theorem prop3_6 (d dq c10 C G W L Et Ev M Hh Dd err eg η1 η2 : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hdq : dq ≤ d)
    (h31 : (1 - d) * M + (c10 * C - d) * Dd + (1 - d) * Ev - (d - dq) * Et - err ≤ Hh)
    (hC : 1 ≤ c10 * C - d) (hD0 : 0 ≤ Dd) (hEv : 0 ≤ Ev) (hEt : Et ≤ L)
    (hMD : G - eg ≤ M + Dd)
    (hq : (d - dq) * L ≤ η1 * W) (herr : err ≤ η2 * W) :
    (1 - d) * G - ((1 - d) * eg + (η1 + η2) * W) ≤ Hh := by
  have hβ : 0 < 1 - d := by linarith
  have h1 : (1 - d) * Dd ≤ (c10 * C - d) * Dd := mul_le_mul_of_nonneg_right (by linarith) hD0
  have h2 : (d - dq) * Et ≤ (d - dq) * L := mul_le_mul_of_nonneg_left hEt (by linarith)
  have h3 : 0 ≤ (1 - d) * Ev := mul_nonneg hβ.le hEv
  have h4 : (1 - d) * (G - eg) ≤ (1 - d) * (M + Dd) := mul_le_mul_of_nonneg_left hMD hβ.le
  nlinarith

end Halving.LowerBound
