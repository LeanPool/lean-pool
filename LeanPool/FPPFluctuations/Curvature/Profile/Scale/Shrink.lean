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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Chart
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform contraction of the intrinsic slope radius on doubling the length (pl:2435–2440). -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem scaleU_le_of_length_le (μ : PtNorm 1) (t : ℝ) {s s' : ℝ}
    (hs : 0 < s) (hss' : s ≤ s') : scaleU μ s' t ≤ scaleU μ s t := by
  have hs' := hs.trans_le hss'
  have h := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hs' t).1.le
    (scaleR_le_sqrt_mul μ hs hss' t) 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hs'.le hs.le)] at h
  unfold scaleU
  rw [div_le_iff₀ hs']
  exact h.trans_eq (by ring)

private theorem secondDiff_scaleU_le_three_quarters (μ : PtNorm 1) (t : ℝ) {s s' : ℝ}
    (hs : 0 < s) (hss' : 2 * s ≤ s') :
    secondDiff μ t (scaleU μ s' t) ≤ (3 / 4) * secondDiff μ t (scaleU μ s t) := by
  have hs' : 0 < s' := by linarith
  have hx : 2 ≤ s' / s := (le_div_iff₀ hs).mpr hss'
  have hx₀ : 0 ≤ s' / s := by positivity
  have hroot : Real.sqrt (s' / s) ≤ (3 / 4) * (s' / s) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt hx₀]
    nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
  have h := (scaleR_le_sqrt_mul μ hs (by linarith) t).trans
    (mul_le_mul_of_nonneg_right hroot (FPPLattice.Provider.scaleR_spec μ hs t).1.le)
  rw [← mul_secondDiff_scaleU μ hs t, ← mul_secondDiff_scaleU μ hs' t] at h
  have heq : (3 / 4) * (s' / s) * (s * secondDiff μ t (scaleU μ s t)) =
      s' * ((3 / 4) * secondDiff μ t (scaleU μ s t)) := by field_simp
  rw [heq] at h
  exact le_of_mul_le_mul_left h hs'

/-- The secant to twice the radius bounds how much contraction is needed to reduce its cost. -/
private theorem profileScale_secondDiff_contraction (μ : PtNorm 1) (t : ℝ) {u v D : ℝ}
    (hu : 0 < u) (hvu : v ≤ u) (hD : 1 ≤ D)
    (huCost : 0 < secondDiff μ t u)
    (hvCost : secondDiff μ t v ≤ (3 / 4) * secondDiff μ t u)
    (hdouble : secondDiff μ t (2 * u) ≤ D * secondDiff μ t u) :
    v ≤ (1 - 1 / (4 * D)) * u := by
  let θ := (u - v) / (2 * u - v)
  have hden : 0 < 2 * u - v := by linarith
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hvu) hden.le
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  have havg : θ * (2 * u) + (1 - θ) * v = u := by
    have hθeq : θ * (2 * u - v) = u - v := div_mul_cancel₀ _ hden.ne'
    linarith only [hθeq]
  have hc := (secondDiff_convexOn μ t).2 (mem_univ (2 * u)) (mem_univ v) hθ hθ' (by ring)
  rw [smul_eq_mul, smul_eq_mul, havg] at hc
  have hcost : secondDiff μ t u ≤ (θ * D + 3 / 4) * secondDiff μ t u := by
    calc
      _ ≤ θ * secondDiff μ t (2 * u) + (1 - θ) * secondDiff μ t v := hc
      _ ≤ θ * (D * secondDiff μ t u) + 1 * ((3 / 4) * secondDiff μ t u) :=
        add_le_add (mul_le_mul_of_nonneg_left hdouble hθ)
          (mul_le_mul (by linarith) hvCost (secondDiff_nonneg μ t v) zero_le_one)
      _ = _ := by ring
  have hθlower : 1 / (4 * D) ≤ θ := by
    apply (div_le_iff₀ (by linarith : 0 < 4 * D)).mpr
    have hh : 1 ≤ θ * D + 3 / 4 :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using hcost) huCost
    nlinarith
  have hθupper : θ ≤ (u - v) / u :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hu (by linarith)
  have hh := (le_div_iff₀ hu).mp (hθlower.trans hθupper)
  linarith only [hh]

/-- g:shrink (pl:2438–2440). -/
theorem scaleU_shrink_of_useful_of_inputs
    (h_slopeCost_deriv_adjacent_doubling_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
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
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t := by
  obtain ⟨hd, _, K, hK, hadj⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨p, Q, _, _, C, hp, hpQ, _, _, hC, hchart⟩ :=
    profileScale_secondDiff_bounds_of_adjacent μ hd hK hadj
  have hchart' : ∀ t : ℝ, |t| ≤ 5 / 4 → |t| ≤ 11 / 8 := fun _ ht => ht.trans (by norm_num)
  obtain ⟨m, hm, hmin⟩ := profileScale_exists_secondDiff_lower μ hd (1 / 32)
    (fun t ht => ((hchart t (hchart' t ht)).1 _ (by norm_num) (by norm_num)).1)
  obtain ⟨L, hL, hcut⟩ := profileScale_exists_scaleU_le μ (by norm_num : 0 < (1 / 32 : ℝ)) hm hmin
  let D := max 1 (C * (2 : ℝ) ^ Q)
  have hD : 1 ≤ D := le_max_left ..
  have hρ : 0 < 1 / (4 * D) := by positivity
  have hρ' : 1 / (4 * D) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨1 - 1 / (4 * D), L, sub_pos.mpr hρ', by linarith, hL, ?_⟩
  intro t ht s s' hs hss'
  have hspos := zero_lt_one.trans_le (hL.trans hs)
  let u := scaleU μ s t
  have hu : 0 < u := scaleU_pos μ hspos t
  have hU : 2 * u ≤ 1 / 16 := by linarith only [hcut t ht s hs]
  apply profileScale_secondDiff_contraction μ t hu
    (scaleU_le_of_length_le μ t hspos (by linarith)) hD
    ((hchart t (hchart' t ht)).1 u hu (by linarith)).1
    (secondDiff_scaleU_le_three_quarters μ t hspos hss')
  have hh := ((hchart t (hchart' t ht)).2 u (2 * u) hu (by linarith) hU).2
  rw [mul_div_cancel_right₀ _ hu.ne'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (secondDiff_nonneg μ t u))

end FPPCurvature
