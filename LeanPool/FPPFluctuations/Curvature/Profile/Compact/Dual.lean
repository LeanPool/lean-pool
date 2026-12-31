/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The minimum and derivative of the dual slope cost on the open chart. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private theorem compact_slopeCost_lower (μ : PtNorm 1) (t : ℝ) :
    μ.val (pt2 0 1) * |t| - slopeCost μ 0 ≤ slopeCost μ t := by
  have heq : pt2 1 t - pt2 1 0 = t • pt2 0 1 := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (1 : ℝ) - 1 = t * 0
      ring
    · apply PiLp.ext
      intro i
      change t - 0 = t * 1
      ring
  have h := map_add_le_add μ.val (pt2 1 t) (-pt2 1 0)
  rw [← sub_eq_add_neg, heq, map_smul_eq_mul, Real.norm_eq_abs, map_neg_eq_map] at h
  unfold slopeCost
  linarith only [h]

private theorem compact_exists_tilt_min (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (p : ℝ) (hp : |p| < μ.val (pt2 0 1)) :
    ∃ t₀ : ℝ, deriv (slopeCost μ) t₀ = p ∧
      (∀ t : ℝ, slopeCost μ t₀ - p * t₀ ≤ slopeCost μ t - p * t) ∧
      dualSlopeCost μ p = slopeCost μ t₀ - p * t₀ := by
  let L := μ.val (pt2 0 1) - |p|
  have hL : 0 < L := sub_pos.mpr hp
  let R := 2 * slopeCost μ 0 / L
  have hcont : Continuous fun t : ℝ => slopeCost μ t - p * t :=
    hd.continuous.sub (continuous_const.mul continuous_id)
  have hco : ∀ᶠ t : ℝ in cocompact ℝ,
      slopeCost μ 0 - p * 0 ≤ slopeCost μ t - p * t := by
    filter_upwards [isCompact_Icc (a := -R) (b := R) |>.compl_mem_cocompact] with t ht
    have hR : R ≤ |t| := le_of_lt (lt_of_not_ge (fun h => ht (abs_le.mp h)))
    have hmul := (div_le_iff₀ hL).mp (show 2 * slopeCost μ 0 / L ≤ |t| from hR)
    have hprod := le_abs_self (p * t)
    rw [abs_mul] at hprod
    dsimp only [L] at hmul
    rw [mul_zero, sub_zero]
    linarith only [compact_slopeCost_lower μ t, hprod, hmul]
  obtain ⟨t₀, hmin⟩ := hcont.exists_forall_le' 0 hco
  have hlocal : IsLocalMin (fun t : ℝ => slopeCost μ t - p * t) t₀ :=
      (show IsMinOn (fun t : ℝ => slopeCost μ t - p * t) univ t₀ from
      fun t _ => hmin t).isLocalMin (by simp)
  have hlin : HasDerivAt (fun t : ℝ => p * t) p t₀ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t₀).const_mul p
  have hz := hlocal.hasDerivAt_eq_zero ((hd t₀).hasDerivAt.sub hlin)
  refine ⟨t₀, sub_eq_zero.mp hz, hmin, ?_⟩
  rw [dualSlopeCost]
  exact le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr hmin⟩ t₀) (le_ciInf hmin)


private theorem compact_strictMono_deriv (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hd : Differentiable ℝ (slopeCost μ)) : StrictMono (deriv (slopeCost μ)) := by
  intro x y hxy
  have hc := slopeCost_convexOn μ
  have hleft := hc.deriv_le_slope (mem_univ x) (mem_univ y) hxy (hd x)
  have hright := hc.slope_le_deriv (mem_univ x) (mem_univ y) hxy (hd y)
  by_contra! hle
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith only [hxy]
  have hmid := hc.deriv_le_slope (mem_univ x) (mem_univ m) hxm (hd x)
  have heq : slope (slopeCost μ) x y = deriv (slopeCost μ) x :=
    le_antisymm (hright.trans hle) hleft
  have hyEq : slopeCost μ y - slopeCost μ x = (y - x) * deriv (slopeCost μ) x := by
    rw [slope_fun_def_field] at heq
    rw [(div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp heq, mul_comm]
  rw [slope_fun_def_field, le_div_iff₀ (sub_pos.mpr hxm)] at hmid
  have hpos := secondDiff_pos_of_strictConvex μ hS m (u := (y - x) / 2)
    (div_ne_zero (sub_ne_zero.mpr hxy.ne') (by norm_num))
  rw [secondDiff, show m + (y - x) / 2 = y by dsimp [m]; ring,
    show m - (y - x) / 2 = x by dsimp [m]; ring] at hpos
  have hfac : m - x = (y - x) / 2 := by dsimp [m]; ring
  rw [hfac, ← mul_div_assoc, mul_comm (deriv (slopeCost μ) x), ← hyEq] at hmid
  linarith only [hmid, hpos]

private theorem compact_dual_hasDerivAt (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : StrictMono (deriv (slopeCost μ)))
    {p tp : ℝ} (hp : |p| < μ.val (pt2 0 1)) (htp : deriv (slopeCost μ) tp = p)
    (hmin : ∀ t : ℝ, slopeCost μ tp - p * tp ≤ slopeCost μ t - p * t)
    (hvalue : dualSlopeCost μ p = slopeCost μ tp - p * tp) :
    HasDerivAt (dualSlopeCost μ) (-tp) p := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hchart : {q : ℝ | |q| < μ.val (pt2 0 1)} ∈ 𝓝 p :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hp
  have hlow : deriv (slopeCost μ) (tp - ε / 2) < p := by
    rw [← htp]
    exact hm (by linarith only [hε])
  have hhigh : p < deriv (slopeCost μ) (tp + ε / 2) := by
    rw [← htp]
    exact hm (by linarith only [hε])
  filter_upwards [nhdsWithin_le_nhds hchart,
    nhdsWithin_le_nhds (Ioo_mem_nhds hlow hhigh), self_mem_nhdsWithin] with q hq hinterval hne
  obtain ⟨tq, htq, hqmin, hqvalue⟩ := compact_exists_tilt_min μ hd q hq
  have htl : tp - ε / 2 < tq := hm.lt_iff_lt.mp (htq ▸ hinterval.1)
  have htu : tq < tp + ε / 2 := hm.lt_iff_lt.mp (htq ▸ hinterval.2)
  have hlo : -(q - p) * tq ≤ dualSlopeCost μ q - dualSlopeCost μ p := by
    rw [hqvalue, hvalue]
    linarith only [hmin tq]
  have hhi : dualSlopeCost μ q - dualSlopeCost μ p ≤ -(q - p) * tp := by
    rw [hqvalue, hvalue]
    linarith only [hqmin tp]
  rw [Real.dist_eq, slope_fun_def_field, abs_lt]
  have hne' : q ≠ p := hne
  rcases hne'.lt_or_gt with hlt | hgt
  · have ha := (div_le_iff_of_neg (sub_neg.mpr hlt)).2
      (show -tq * (q - p) ≤ dualSlopeCost μ q - dualSlopeCost μ p by linarith only [hlo])
    have hb := (le_div_iff_of_neg (sub_neg.mpr hlt)).2
      (show dualSlopeCost μ q - dualSlopeCost μ p ≤ -tp * (q - p) by linarith only [hhi])
    exact ⟨by linarith only [hb, hε], by linarith only [ha, htl, hε]⟩
  · have ha := (le_div_iff₀ (sub_pos.mpr hgt)).2
      (show -tq * (q - p) ≤ dualSlopeCost μ q - dualSlopeCost μ p by linarith only [hlo])
    have hb := (div_le_iff₀ (sub_pos.mpr hgt)).2
      (show dualSlopeCost μ q - dualSlopeCost μ p ≤ -tp * (q - p) by linarith only [hhi])
    exact ⟨by linarith only [ha, htu, hε], by linarith only [hb, hε]⟩

/-- The dual slope cost has derivative equal to the negative minimizing slope (pl:2505–2508). -/
theorem dualSlopeCost_hasDerivAt_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_slopeCost_deriv_adjacent_doubling_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
          0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
          0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
          deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
            C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
          deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
            C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ p : ℝ, |p| < μ.val (pt2 0 1) → ∃ tp : ℝ,
      (∀ t : ℝ, deriv (slopeCost μ) t = p ↔ t = tp) ∧
      (∀ t : ℝ, slopeCost μ tp - p * tp ≤ slopeCost μ t - p * t) ∧
      dualSlopeCost μ p = slopeCost μ tp - p * tp ∧
      HasDerivAt (dualSlopeCost μ) (-tp) p := by
  intro p hp
  have hd := (h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ).1
  have hm := compact_strictMono_deriv μ (h_strictConvex_timeConstant_of_useful F hU P hP μ hμ) hd
  obtain ⟨tp, htp, hmin, hvalue⟩ := compact_exists_tilt_min μ hd p hp
  exact ⟨tp, fun t => by rw [← htp, hm.injective.eq_iff], hmin, hvalue,
    compact_dual_hasDerivAt μ hd hm hp htp hmin hvalue⟩

/-- Perturbing the slope derivative by a small uniform amount stays in the dual chart. -/
theorem abs_deriv_slopeCost_add_lt_of_useful_of_inputs
    (h_exists_abs_deriv_slopeCost_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ x : ℝ, |x| ≤ κ →
      |deriv (slopeCost μ) t + x| < μ.val (pt2 0 1) := by
  obtain ⟨κ, hκ, hbound⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  refine ⟨κ / 2, by positivity, fun t ht x hx => ?_⟩
  have h := abs_add_le (deriv (slopeCost μ) t) x
  linarith only [h, hbound t ht, hx, hκ]

end FPPCurvature
