/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.Comparison
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Deterministic confinement of a low-cost connection in one layer (pl:3744). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open scoped ENNReal

/-- The uniform positive scale needed to absorb the rounding error. -/
theorem ends_exists_scaleR_lower (μ : PtNorm 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, 0 < s → r ≤ scaleR μ s t := by
  let A := μ.val (pt2 0 1)
  have hA : 0 ≤ A := apply_nonneg _ _
  let r := (1 + A)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  refine ⟨r, hr, fun s t hs => ?_⟩
  apply int_le_scaleR_of_mul_secondDiff_le μ hs t hr
  let u := r ^ 2 / s
  have hu : 0 ≤ u := by positivity
  have hp := (le_abs_self (slopeCost μ (t + u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t + u) t)
  have hm := (le_abs_self (slopeCost μ (t - u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t - u) t)
  rw [add_sub_cancel_left, abs_of_nonneg hu] at hp
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu] at hm
  have hsec : secondDiff μ t u ≤ A * u := by unfold secondDiff; dsimp [A]; linarith
  calc
    s * secondDiff μ t u ≤ s * (A * u) := mul_le_mul_of_nonneg_left hsec hs.le
    _ = A * r ^ 2 := by dsimp [u]; field_simp
    _ ≤ r := by
      have hh : A * r ≤ 1 := by
        dsimp [r]
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hh hr.le]

private theorem ends_reducedCost_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y w : Vertex 1} (π : (latticeGraph 1).Walk x y) (hw : w ∈ π.support) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (π.takeUntil w hw) +
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.dropUntil w hw) =
        reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  simp only [reducedCost, tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  have hc := walkCost_append ω (π.takeUntil w hw) (π.dropUntil w hw)
  rw [Walk.take_spec] at hc
  rw [hc, NNReal.coe_add]
  ring

private theorem ends_log_profile (C z m a J : ℝ) (hC : 0 < C) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (ha : 2 ≤ a) (hJ : 1 ≤ J) (hap : a ≤ m + 2 + J) :
    (z + Real.log 3 + Real.log a) ^ C ≤
      (z + 2 * Real.log (3 + J) + 2 * C) ^ C * (1 + m) ^ (1 / 2 : ℝ) := by
  have hbase : 1 ≤ 1 + m := by linarith
  let δ : ℝ := (2 * C)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hp : 1 ≤ (1 + m) ^ δ := Real.one_le_rpow hbase hδ.le
  have hJ' : (0 : ℝ) < 3 + J := by linarith
  have hlog : Real.log a ≤ Real.log (3 + J) + (2 * C) * (1 + m) ^ δ := by
    calc
      Real.log a ≤ Real.log ((3 + J) * (1 + m)) := Real.log_le_log (by linarith)
        (by nlinarith only [hap, hm, mul_nonneg (show 0 ≤ 2 + J by linarith) hm])
      _ = Real.log (3 + J) + Real.log (1 + m) := Real.log_mul hJ'.ne' (by positivity)
      _ ≤ _ := by
        have h := Real.log_le_rpow_div (by positivity : 0 ≤ 1 + m) hδ
        dsimp [δ] at h
        rw [div_inv_eq_mul, mul_comm] at h
        exact add_le_add_right h _
  have hlogJ : 0 ≤ Real.log (3 + J) := Real.log_nonneg (by linarith)
  have hlog3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ 3 + J by linarith)
  have hM : 0 ≤ z + 2 * Real.log (3 + J) + 2 * C := by positivity
  have hle : z + Real.log 3 + Real.log a ≤ (z + 2 * Real.log (3 + J) + 2 * C) * (1 + m) ^ δ := by
    nlinarith only [hlog, hlog3,
      mul_nonneg (show 0 ≤ z + 2 * Real.log (3 + J) by positivity) (sub_nonneg.mpr hp)]
  have he : δ * C = 1 / 2 := by dsimp [δ]; field_simp
  rw [← he, Real.rpow_mul (by linarith : 0 ≤ 1 + m), ← Real.mul_rpow hM (by positivity)]
  have hlogA : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  exact Real.rpow_le_rpow (by positivity) hle hC.le

/-- Splitting at a visit and applying the linear test to both pieces bounds its offset. -/
theorem ends_offset_le_of_intervalTests (μ : PtNorm 1) (t h : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (i : ℤ) {c u ε C z V J : ℝ} (hc : 0 < c) (hC : 0 < C) (hJ : 1 ≤ J)
    (hz : 0 ≤ z) (hV : 0 ≤ V) (ω : Config 1)
    (hTest : IntervalTests μ t h L i (i + 1) c u ε C z ω) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L i (i + 1) π)
    (hx : |lineOffset t h x| ≤ J * scaleW μ L t) (hy : |lineOffset t h y| ≤ J * scaleW μ L t)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ V * scaleR μ L t)
    (w : Vertex 1) (hw : w ∈ π.support) :
    |lineOffset t h w| ≤
      (1 + (J + V / c + (2 * C / c) * (z + 2 * Real.log (3 + J) + 2 * C) ^ C) ^ 2) *
        scaleW μ L t := by
  let R := scaleR μ L t
  let W := scaleW μ L t
  let f := lineOffset t h
  let E := (z + 2 * Real.log (3 + J) + 2 * C) ^ C
  let K := J + V / c + (2 * C / c) * E
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hR : 0 < R := (Provider.scaleR_spec μ hL₀ t).1
  have hW : 0 < W := scaleW_pos μ hL₀ t
  have hWR : W = R ^ 2 := rfl
  have hlogJ : 0 ≤ Real.log (3 + J) := Real.log_nonneg (by linarith)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hKJ : J ≤ K := le_add_of_nonneg_right (by positivity) |>.trans
    (show J + V / c ≤ K from le_add_of_nonneg_right (by positivity))
  have hK : 1 ≤ K := hJ.trans hKJ
  change |f w| ≤ (1 + K ^ 2) * W
  by_cases hn : π.Nil
  · have hlen := Walk.length_eq_zero_iff.mpr hn
    cases π with
    | nil =>
      have hw' : w = x := by simpa using hw
      rw [hw']
      apply hx.trans (mul_le_mul_of_nonneg_right _ hW.le)
      have hh := mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ K by linarith)
      nlinarith only [hh, hKJ]
    | cons hd p => simp at hlen
  have hstrip := (isLayeredWalk_iff_isStripWalk hL i π).mp hπ
  have hs (v : Vertex 1) (hv : v ∈ π.support) :
      i * L ≤ v.1 ∧ v.1 ≤ (i + 1) * L := by
    obtain ⟨e, he, hv'⟩ := (π.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
    rw [Walk.edges, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact (hstrip d hd).1 v hv'
  let m := |f w| / W
  have hm : 0 ≤ m := div_nonneg (abs_nonneg _) hW.le
  let A := π.takeUntil w hw
  let B := π.dropUntil w hw
  have hlin {a b : Vertex 1} (p : (latticeGraph 1).Walk a b)
      (hp : IsLayeredWalk L i (i + 1) p) (hsub : p.support ⊆ π.support) :
      c * |lineOffset t 0 (b - a)| / R - testError μ t h C z L L a b ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p := by
    have hface : ((i : ℝ) * L) + L = (↑i + 1) * L := by ring
    have hh := hTest.1 L ((i : ℝ) * L) le_rfl le_rfl (by rw [hface, Int.cast_add, Int.cast_one]) a
      b p hp
      (fun v hv => by
        obtain ⟨hlo, hhi⟩ := hs v (hsub hv)
        exact ⟨by exact_mod_cast hlo, by rw [hface]; exact_mod_cast hhi⟩)
    simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_left, one_mul] using hh
  have hA := hlin A (hπ.takeUntil hw) (π.support_takeUntil_subset_support hw)
  have hB := hlin B (hπ.dropUntil hw) (π.support_dropUntil_subset_support hw)
  have hErr {a b : Vertex 1} (hab : |f a| + |f b| ≤ J * W + |f w|) :
      testError μ t h C z L L a b ≤ C * (E * (1 + m) ^ (1 / 2 : ℝ)) * R := by
    have hlo : 2 ≤ profileH μ t h L a b := by
      unfold profileH
      exact le_add_of_nonneg_right (div_nonneg (by positivity) hW.le)
    have hhi : profileH μ t h L a b ≤ m + 2 + J := by
      have hh := div_le_div_of_nonneg_right hab hW.le
      rw [add_div (J * W), mul_div_cancel_right₀ _ hW.ne'] at hh
      unfold profileH
      change 2 + (|f a| + |f b|) / W ≤ |f w| / W + 2 + J
      linarith
    unfold testError
    rw [div_self hL₀.ne']
    norm_num only
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ends_log_profile C z m _ J hC hz hm hlo hJ hhi) hC.le) hR.le
  have hEA := hErr (a := x) (b := w) (add_le_add_left hx _)
  have hEB := hErr (a := w) (b := y) (by linarith only [hy])
  have hd : |f w| - J * W ≤ |lineOffset t 0 (w - x)| := by
    rw [← lineOffset_sub]
    linarith only [abs_sub_abs_le_abs_sub (f w) (f x), hx]
  have hD := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) hR.le
  have hN : 0 ≤ c * |lineOffset t 0 (y - w)| / R := by positivity
  have htotal := ends_reducedCost_split μ t ω π hw
  have hineq : c * (|f w| - J * W) / R ≤ V * R + 2 * (C * (E * (1 + m) ^ (1 / 2 : ℝ)) * R) := by
    linarith only [hA, hB, hEA, hEB, hD, hN, htotal, hcost]
  have hmW : m * W = |f w| := div_mul_cancel₀ _ hW.ne'
  rw [← hmW, ← sub_mul, hWR] at hineq
  rw [show c * ((m - J) * R ^ 2) / R = c * (m - J) * R by field_simp] at hineq
  have hnorm := (mul_le_mul_iff_left₀ hR).mp (show c * (m - J) * R ≤
      (V + 2 * C * E * (1 + m) ^ (1 / 2 : ℝ)) * R by linarith only [hineq])
  let s := Real.sqrt (1 + m)
  have hsEq : s ^ 2 = 1 + m := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hl : m - J ≤ V / c + (2 * C / c) * E * s := by
    have hh := (le_div_iff₀ hc).mpr (show (m - J) * c ≤
      V + 2 * C * E * (1 + m) ^ (1 / 2 : ℝ) by linarith only [hnorm])
    convert hh using 1
    dsimp only [s]
    rw [Real.sqrt_eq_rpow]
    field_simp
  have hlinear : m ≤ K * s := by
    dsimp [K]
    nlinarith only [hl, mul_nonneg (show 0 ≤ J + V / c by positivity) (sub_nonneg.mpr hs1)]
  have hmBound : m ≤ 1 + K ^ 2 := by
    by_cases hm1 : m ≤ 1
    · nlinarith only [hm1, sq_nonneg K]
    · have hsq : m ^ 2 ≤ K ^ 2 * (1 + m) := by
        have hh := pow_le_pow_left₀ hm hlinear 2
        rw [mul_pow, hsEq] at hh
        exact hh
      by_contra! h
      nlinarith only [hsq, mul_pos (sub_pos.mpr h) (show 0 < 1 + m by positivity)]
  rw [← hmW]
  exact mul_le_mul_of_nonneg_right hmBound hW.le

end FPPCurvature
