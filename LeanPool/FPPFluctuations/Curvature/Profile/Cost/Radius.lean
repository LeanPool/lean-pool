/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Budget
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale comparisons and absorption of the near-slope chord error. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At scale one the rough bound is uniform on the profile chart. -/
theorem profileCost_scaleR_one_upper (μ : PtNorm 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → scaleR μ 1 t ≤ D := by
  obtain ⟨_, C, _, hC, hrough⟩ := scaleRA_rough μ
  refine ⟨2 * C, by positivity, fun t ht => ?_⟩
  have H := (hrough t (ht.trans (by norm_num)) 1 1 le_rfl zero_lt_one).2
  rw [scaleRA_one] at H
  simpa only [one_pow, Real.sqrt_one, one_mul, ← two_mul, mul_one, mul_comm C] using H

/-- A power-ratio upper bound below exponent one half makes the slope unit uniformly small. -/
theorem profileCost_scaleU_le_eventually (μ : PtNorm 1) {C β : ℝ}
    (hC : 0 < C) (hβ : β < 1 / 2)
    (hrat : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s t ≤ C * s ^ β * scaleR μ 1 t)
    {d : ℝ} (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ s : ℝ, T ≤ s → ∀ t : ℝ, |t| ≤ 5 / 4 → scaleU μ s t ≤ d := by
  obtain ⟨D, hD, hD'⟩ := profileCost_scaleR_one_upper μ
  have hlim := (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * β by linarith only [hβ])).const_mul ((C *
    D) ^ 2)
  rw [mul_zero] at hlim
  have he := hlim.eventually (gt_mem_nhds hd)
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro s hs t ht
  have hs₁ := (le_max_left 1 T).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hR := (Provider.scaleR_spec μ hs₀ t).1
  have hle : scaleR μ s t ≤ (C * D) * s ^ β := calc
    _ ≤ C * s ^ β * scaleR μ 1 t := hrat t ht s hs₁
    _ ≤ C * s ^ β * D := mul_le_mul_of_nonneg_left (hD' t ht) (by positivity)
    _ = _ := by ring
  calc
    scaleU μ s t ≤ (((C * D) * s ^ β) ^ 2) / s :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hR.le hle 2) hs₀.le
    _ = (C * D) ^ 2 * s ^ (-(1 - 2 * β)) := by
      rw [mul_pow, ← Real.rpow_natCast (s ^ β) 2, ← Real.rpow_mul hs₀.le]
      norm_num only [Nat.cast_ofNat]
      rw [mul_div_assoc, show -(1 - 2 * β) = β * 2 - 1 by ring, Real.rpow_sub hs₀, Real.rpow_one]
    _ ≤ d := (hT s ((le_max_right 1 T).trans hs)).le

/-- For transverse size above one, the deterministic profile dominates a constant times the
second-difference energy at that size. The factor four is from the maximum longitudinal length. -/
theorem profileCost_E_le_K (μ : PtNorm 1) {t s l y B c C p d : ℝ}
    (hs : 0 < s) (hl : s / 2 ≤ l) (hl' : l ≤ 4 * s)
    (hB : 0 < B) (hBy : B * scaleW μ s t = |y|)
    (hδ : B * scaleU μ s t ≤ d) (hc : 0 < c) (hC : 0 < C)
    (htan : ∀ u : ℝ, 0 < u → u ≤ d →
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u))
    (hpow : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ d →
      secondDiff μ t v ≤ C * (v / u) ^ p * secondDiff μ t u) :
    (c / (2 * C * (4 : ℝ) ^ p)) * profileE μ t s B ≤ profileK μ t l y := by
  let V := B * scaleU μ s t
  let U := V / 4
  let f := regTangent μ t (deriv (slopeCost μ) t)
  have hV : 0 < V := mul_pos hB (scaleU_pos μ hs t)
  have hU : 0 < U := by dsimp [U]; positivity
  have hUV : U ≤ V := by dsimp [U]; linarith only [hV]
  have hl₀ : 0 < l := by linarith only [hs, hl]
  have hV' : V = |y| / s := by
    change B * (scaleW μ s t / s) = _
    rw [← mul_div_assoc, hBy]
  have habs : U ≤ |y / l| := by
    rw [show U = |y| / (4 * s) by rw [show U = V / 4 from rfl, hV']; ring]
    rw [abs_div, abs_of_pos hl₀]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hl₀ hl'
  let a := U / |y / l|
  have hapos : 0 < a := div_pos hU (hU.trans_le habs)
  have ha₁ : a ≤ 1 := (div_le_one (hU.trans_le habs)).mpr habs
  have ht := htan U hU (hUV.trans hδ)
  have hcU : c * secondDiff μ t U ≤ f (a * (y / l)) := by
    rcases le_or_gt 0 (y / l) with hv | hv
    · have hne : y / l ≠ 0 := abs_pos.mp (hU.trans_le habs)
      rw [show a * (y / l) = U by dsimp [a]; rw [abs_of_nonneg hv, div_mul_cancel₀ _ hne]]
      exact ht.1
    · rw [show a * (y / l) = -U by dsimp [a]; rw [abs_of_neg hv]; field_simp [hv.ne,
    (div_ne_zero_iff.mp hv.ne).1]]
      exact ht.2
  have hf := profileCost_regTangent_contract μ t (deriv (slopeCost μ) t) (y / l) hapos.le ha₁
  have hfn : 0 ≤ f (y / l) := by
    apply nonneg_of_mul_nonneg_right _ hapos
    exact (mul_nonneg hc.le (secondDiff_nonneg μ t U)).trans (hcU.trans hf)
  have hsmall := hcU.trans (hf.trans (mul_le_of_le_one_left hfn ha₁))
  have hbig := hpow U V hU hUV hδ
  rw [show V / U = 4 by dsimp [U]; field_simp [hV.ne']] at hbig
  let D := C * (4 : ℝ) ^ p
  have hD : 0 < D := by dsimp [D]; positivity
  have hsml : (c / D) * secondDiff μ t V ≤ f (y / l) := calc
    _ ≤ (c / D) * (D * secondDiff μ t U) := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = c * secondDiff μ t U := by field_simp
    _ ≤ _ := hsmall
  rw [show 2 * C * (4 : ℝ) ^ p = 2 * D by dsimp [D]; ring]
  change (c / (2 * D)) * (s * secondDiff μ t V) ≤ l * f (y / l)
  calc
    _ = (s / 2) * ((c / D) * secondDiff μ t V) := by ring
    _ ≤ (s / 2) * f (y / l) := mul_le_mul_of_nonneg_left hsml (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hfn

end FPPCurvature
