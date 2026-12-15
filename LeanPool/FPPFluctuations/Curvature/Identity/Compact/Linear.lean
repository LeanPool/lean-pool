/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalized linear inequalities for walks in a joined-test window. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At the length of the used layers the time difference controls the joined-test error. -/
theorem compact_walk_linear_at_used_length
    {μ : PtNorm 1} {t r H c u ε T K : ℝ} {o : Vertex 1} {L : ℕ} {a b : ℤ}
    {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (hL : 1 ≤ L) (hr : 0 < r) (hH : 0 < H)
    (hc : 0 < c) (hT : 0 ≤ T) (hK : 0 < K)
    (hwindow : ((b : ℝ) - a) * L ≤ H * r)
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    (hqpos : ∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t)
    (hQr : 0 < scaleR μ r t)
    (hqup : ∀ l : ℝ, 1 ≤ l → l ≤ H * r →
      scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π)
    (hErr : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ H * r →
      E l x y ≤ T * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t) :
    ∃ d : ℝ, 0 < d ∧ d ≤ H ∧ d ≤ |scaledU o r y - scaledU o r x| + 2 * L / r ∧
      0 ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π / scaleR μ r t + T * d ^ (1 / 20 : ℝ) ∧
      c * |scaledY μ t o r y - scaledY μ t o r x| ≤
        K * d ^ (1 / 10 : ℝ) *
          (reducedCost μ t (deriv (slopeCost μ) t) ω π / scaleR μ r t + T * d ^ (1 / 20 : ℝ)) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hn : π.Nil
  · cases hn
    refine ⟨min H ((L : ℝ) / r), by positivity, min_le_left .., ?_, ?_, ?_⟩
    · have hpos : (0 : ℝ) ≤ (L : ℝ) / r := by positivity
      have hh := min_le_right H ((L : ℝ) / r)
      rw [sub_self, abs_zero, zero_add, mul_div_assoc]
      linarith only [hh, hpos]
    · simp only [reducedCost, walkCost, Walk.darts_nil, List.map_nil, List.sum_nil, NNReal.coe_zero,
        sub_self, tangentLine, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, mul_zero,
        add_zero, zero_div, zero_add]
      positivity
    · simp only [sub_self, abs_zero, mul_zero, reducedCost, walkCost, Walk.darts_nil, List.map_nil,
        List.sum_nil, NNReal.coe_zero, tangentLine, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
        Int.cast_zero, add_zero, zero_div, zero_add]
      positivity
  obtain ⟨l, hlL, hlW, hgap, hlin⟩ := compact_linear_short hL hwindow htest π hπ hn
  have hl := hLr.trans hlL
  have hl' : 0 < l := by linarith
  have hlW' := hlW.trans hwindow
  let d := l / r
  have hd : 0 < d := by dsimp [d]; positivity
  have hdH : d ≤ H := (div_le_iff₀ hr).mpr hlW'
  have hdgap : d ≤ |scaledU o r y - scaledU o r x| + 2 * L / r := by
    rw [compact_scaledU_sub, abs_div, abs_of_pos hr, ← add_div]
    exact div_le_div_of_nonneg_right hgap hr.le
  let Q := scaleR μ r t
  let q := scaleR μ l t
  let W := scaleW μ r t
  let A := reducedCost μ t (deriv (slopeCost μ) t) ω π
  let e := T * d ^ (1 / 20 : ℝ)
  let Y := |scaledY μ t o r y - scaledY μ t o r x|
  have hq : 0 < q := hqpos l hl
  have hW : W = Q ^ 2 := rfl
  have hWpos : 0 < W := hW ▸ sq_pos_of_pos hQr
  have hY : |lineOffset t 0 (y - x)| = Y * W := by
    dsimp [Y]
    rw [compact_scaledY_sub, abs_div, abs_of_pos hWpos, div_mul_cancel₀ _ hWpos.ne']
  have he : E l x y ≤ e * Q := hErr l hlL hlW'
  have hstep : c * (Y * W) / q ≤ A + e * Q := by
    rw [hY] at hlin
    linarith only [hlin, he]
  have hnon : 0 ≤ A / Q + e := by
    rw [← mul_div_cancel_right₀ e hQr.ne', ← add_div]
    apply div_nonneg _ hQr.le
    exact (by positivity : 0 ≤ c * (Y * W) / q).trans hstep
  have hmul := (div_le_iff₀ hq).mp hstep
  have hQne : Q ≠ 0 := hQr.ne'
  have hrel : c * Y ≤ (q / Q) * (A / Q + e) := by
    rw [hW] at hmul
    calc
      _ = (c * (Y * Q ^ 2)) / Q ^ 2 := by field_simp [hQne]
      _ ≤ ((A + e * Q) * q) / Q ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = _ := by field_simp [hQne]
  have hratio : q / Q ≤ K * d ^ (1 / 10 : ℝ) := (div_le_iff₀ hQr).mpr (hqup l hl hlW')
  exact ⟨d, hd, hdH, hdgap, hnon, hrel.trans (mul_le_mul_of_nonneg_right hratio hnon)⟩

/-- Use a fixed upper bound on the layer length to compare the cost and transverse change. -/
theorem compact_linear_uniform {A c Y T K H d : ℝ} (hT : 0 ≤ T) (hK : 0 < K)
    (hd : 0 < d) (hdH : d ≤ H)
    (hn : 0 ≤ A + T * d ^ (1 / 20 : ℝ))
    (hlin : c * Y ≤ K * d ^ (1 / 10 : ℝ) * (A + T * d ^ (1 / 20 : ℝ))) :
    c / (K * H ^ (1 / 10 : ℝ)) * Y - T * H ^ (1 / 20 : ℝ) ≤ A := by
  have hH := hd.trans_le hdH
  have hpow (p : ℝ) (hp : 0 ≤ p) : d ^ p ≤ H ^ p := Real.rpow_le_rpow hd.le hdH hp
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow (1 / 10) (by norm_num)) hK.le) hn
  have hprod' := mul_le_mul_of_nonneg_left
    (add_le_add (show A ≤ A from le_rfl) (mul_le_mul_of_nonneg_left (hpow (1 / 20) (by norm_num))
      hT))
    (show 0 ≤ K * H ^ (1 / 10 : ℝ) by positivity)
  have he : c * Y ≤ K * H ^ (1 / 10 : ℝ) * (A + T * H ^ (1 / 20 : ℝ)) :=
    hlin.trans (hprod.trans hprod')
  apply sub_le_iff_le_add.mpr
  rw [show c / (K * H ^ (1 / 10 : ℝ)) * Y = c * Y / (K * H ^ (1 / 10 : ℝ)) by ring]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (A + _)])

/-- At small relative lengths the error and the displacement both decay by powers. -/
theorem compact_linear_motion {A c Y T K H d v Lr U : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hT : 0 ≤ T)
    (hd : 0 < d) (hdH : d ≤ H) (hLr : 0 < Lr) (hv : 0 ≤ v) (hv' : v ≤ 1) (hLr' : Lr ≤ 1)
    (hdgap : d ≤ v + 2 * Lr) (hA : A ≤ U)
    (hn : 0 ≤ A + T * d ^ (1 / 20 : ℝ))
    (hlin : c * Y ≤ K * d ^ (1 / 10 : ℝ) * (A + T * d ^ (1 / 20 : ℝ))) :
    Y ≤ (K * (2 : ℝ) ^ (3 / 20 : ℝ) * (U + T * H ^ (1 / 20 : ℝ)) / c) *
      (v + Lr) ^ (1 / 20 : ℝ) := by
  have hH := hd.trans_le hdH
  have hb : 0 < v + Lr := by linarith
  have hbase : v + Lr ≤ 2 := by linarith
  have hp : d ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 : ℝ) * (v + Lr) ^ (1 / 20 : ℝ) := calc
    _ ≤ (2 * (v + Lr)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow hd.le (by linarith) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 10 : ℝ) *
      ((v + Lr) ^ (1 / 20 : ℝ) * (v + Lr) ^ (1 / 20 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb.le,
          ← Real.rpow_add hb (1 / 20) (1 / 20)]
        norm_num
    _ ≤ (2 : ℝ) ^ (1 / 10 : ℝ) *
      ((2 : ℝ) ^ (1 / 20 : ℝ) * (v + Lr) ^ (1 / 20 : ℝ)) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hAT : A + T * d ^ (1 / 20 : ℝ) ≤ U + T * H ^ (1 / 20 : ℝ) :=
    add_le_add hA (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdH (by norm_num)) hT)
  have hle : c * Y ≤ K * ((2 : ℝ) ^ (3 / 20 : ℝ) * (v + Lr) ^ (1 / 20 : ℝ)) *
      (U + T * H ^ (1 / 20 : ℝ)) := by
    exact hlin.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hK.le) hAT hn (by positivity))
  have hi := (le_div_iff₀ hc).mpr (by rwa [mul_comm Y c] : Y * c ≤
    K * ((2 : ℝ) ^ (3 / 20 : ℝ) * (v + Lr) ^ (1 / 20 : ℝ)) * (U + T * H ^ (1 / 20 : ℝ)))
  convert hi using 1
  ring

end FPPCurvature
