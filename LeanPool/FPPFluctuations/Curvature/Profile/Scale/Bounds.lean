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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Chart
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Ratio
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Power bounds for the even and one-sided cost profiles (pl:2442–2446). -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

theorem profileScale_regTangent_nonneg (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (t x : ℝ) : 0 ≤ regTangent μ t (deriv (slopeCost μ) t) x := by
  have h := reg_deriv_supporting_slope μ (hd t) (t + x)
  rw [add_sub_cancel_left] at h
  unfold regTangent
  linarith only [h]

private theorem profileScale_regTangent_le_secondDiff (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (t x : ℝ) :
    regTangent μ t (deriv (slopeCost μ) t) x ≤ 2 * secondDiff μ t |x| := by
  have hn := profileScale_regTangent_nonneg μ hd t (-x)
  have heq : regTangent μ t (deriv (slopeCost μ) t) x +
      regTangent μ t (deriv (slopeCost μ) t) (-x) = 2 * secondDiff μ t |x| := by
    rcases le_total 0 x with hx | hx
    · simp only [abs_of_nonneg hx, regTangent, secondDiff, ← sub_eq_add_neg]
      ring
    · simp only [abs_of_nonpos hx, regTangent, secondDiff, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
  linarith only [heq, hn]

private theorem profileScale_large_radius (μ : PtNorm 1) (t : ℝ) {U m C p u r : ℝ}
    (hU : 0 < U) (hm : 0 < m) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hu : 0 < u) (hr : U < r) (hmin : m ≤ secondDiff μ t U)
    (hpower : u ≤ U → secondDiff μ t U ≤ C * (U / u) ^ p * secondDiff μ t u) :
    r ≤ (U / m * C) * (1 + r / u) ^ p * secondDiff μ t u := by
  have hr₀ := (hU.trans hr).le
  have hd₀ := secondDiff_nonneg μ t u
  have hru₀ := div_nonneg hr₀ hu.le
  have hC₀ := zero_le_one.trans hC
  have hbase : 1 ≤ 1 + r / u := by linarith only [hru₀]
  have habsorb : r / u ≤ (1 + r / u) ^ p := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase hp
    rw [Real.rpow_one] at h
    linarith only [h]
  by_cases huU : u ≤ U
  · have hfactor : r ≤ U * (r / U) ^ p := by
      have h := Real.rpow_le_rpow_of_exponent_le ((one_le_div₀ hU).mpr hr.le) hp
      rw [Real.rpow_one] at h
      exact (div_le_iff₀ hU).mp h |>.trans_eq (mul_comm _ _)
    have hcost : U ≤ U / m * (C * (U / u) ^ p * secondDiff μ t u) := by
      have h := mul_le_mul_of_nonneg_left (hmin.trans (hpower huU)) (div_nonneg hU.le hm.le)
      rwa [div_mul_cancel₀ _ hm.ne'] at h
    calc
      r ≤ U * (r / U) ^ p := hfactor
      _ ≤ (U / m * (C * (U / u) ^ p * secondDiff μ t u)) * (r / U) ^ p :=
        mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg (by positivity) _)
      _ = (U / m * C) * (r / u) ^ p * secondDiff μ t u := by
        rw [show r / u = (U / u) * (r / U) by field_simp, Real.mul_rpow (by positivity) (by
          positivity)]
        ring
      _ ≤ _ := by
        gcongr; linarith
  · have hsec := profileScale_secondDiff_le_ratio_mul μ t hU.le hu (le_of_not_ge huU)
    rw [div_mul_eq_mul_div, le_div_iff₀ hu] at hsec
    have hcost : u ≤ U / m * secondDiff μ t u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      simpa only [mul_comm u m] using (mul_le_mul_of_nonneg_right hmin hu.le).trans hsec
    calc
      r = u * (r / u) := by field_simp
      _ ≤ (U / m * secondDiff μ t u) * (1 + r / u) ^ p := by
        gcongr
      _ ≤ (U / m * C) * (1 + r / u) ^ p * secondDiff μ t u := by
        calc
          _ = (U / m * 1) * (1 + r / u) ^ p * secondDiff μ t u := by ring
          _ ≤ _ := by gcongr

/-- g:power and g:upper (pl:2442–2446). -/
theorem profileE_profileK_bounds_of_useful_of_inputs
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
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t) := by
  obtain ⟨hd, _, K, hK, hadj⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨p, q, _, c, C, hp, hpq, _, hc, _, hchart⟩ :=
    profileScale_secondDiff_bounds_of_adjacent μ hd hK hadj
  let U : ℝ := 1 / 16
  have hU₀ : 0 < U := by norm_num [U]
  have hq := hp.trans_le hpq
  have hchart' : ∀ t : ℝ, |t| ≤ 5 / 4 → |t| ≤ 11 / 8 := fun _ ht => ht.trans (by norm_num)
  obtain ⟨m, hm, hmin⟩ := profileScale_exists_secondDiff_lower μ hd U
    (fun t ht => ((hchart t (hchart' t ht)).1 U hU₀ le_rfl).1)
  let A := max 1 C
  have hA : 1 ≤ A := le_max_left ..
  let V := μ.val (pt2 0 1)
  let D := max (2 * A) (2 * V * (U / m * A))
  have hD₁ : 2 * A ≤ D := le_max_left ..
  have hD₂ : 2 * V * (U / m * A) ≤ D := le_max_right ..
  have hD : 0 < D := (by linarith only [hA] : 0 < 2 * A).trans_le hD₁
  refine ⟨p, q, c, D, U, hp, hpq, hc, hD, hU₀, ?_⟩
  intro t ht s hs
  have hspos := zero_lt_one.trans_le hs
  let u := scaleU μ s t
  have hu : 0 < u := scaleU_pos μ hspos t
  have hdu := secondDiff_nonneg μ t u
  have hsd := mul_nonneg hspos.le hdu
  have hCA : C ≤ A := le_max_right ..
  have hroot : s * secondDiff μ t u = scaleR μ s t := mul_secondDiff_scaleU μ hspos t
  have hpowers := (hchart t (hchart' t ht)).2
  constructor
  · intro B hB hBU
    have hub : u ≤ B * u := le_mul_of_one_le_left hu.le hB
    obtain ⟨hl, hh⟩ := hpowers u (B * u) hu hub hBU
    rw [mul_div_cancel_right₀ _ hu.ne'] at hl hh
    have hCD : C ≤ D := (le_max_right 1 C).trans ((by linarith only [hA] : A ≤ 2 * A).trans hD₁)
    unfold profileE
    change _ ≤ s * secondDiff μ t (B * u) ∧ s * secondDiff μ t (B * u) ≤ _
    rw [← hroot]
    constructor
    · simpa only [mul_left_comm s, ← mul_assoc] using mul_le_mul_of_nonneg_left hl hspos.le
    · calc
        s * secondDiff μ t (B * u) ≤ s * (C * B ^ q * secondDiff μ t u) :=
          mul_le_mul_of_nonneg_left hh hspos.le
        _ = C * B ^ q * (s * secondDiff μ t u) := by ring
        _ ≤ _ := by gcongr
  · intro y
    let r := |y / s|
    have hr : 0 ≤ r := abs_nonneg _
    have hratio : r / u = |y| / scaleW μ s t := by
      dsimp [r, u, scaleU, scaleW]
      rw [abs_div, abs_of_pos hspos]
      field_simp [(FPPLattice.Provider.scaleR_spec μ hspos t).1.ne']
    have hbase : 1 ≤ 1 + r / u := by linarith only [div_nonneg hr hu.le]
    have hpow : 1 ≤ (1 + r / u) ^ q := Real.one_le_rpow hbase (by linarith only [hq])
    have hn := profileScale_regTangent_nonneg μ hd t (y / s)
    refine ⟨mul_nonneg hspos.le hn, ?_⟩
    have hbound : regTangent μ t (deriv (slopeCost μ) t) (y / s) ≤
        D * (1 + r / u) ^ q * secondDiff μ t u := by
      have he := profileScale_regTangent_le_secondDiff μ hd t (y / s)
      rcases le_or_gt r U with hrU | hUr
      · have hd' : secondDiff μ t r ≤ A * (1 + r / u) ^ q * secondDiff μ t u := by
          rcases le_or_gt r u with hru | hur
          · exact (secondDiff_monotoneOn μ t hr hu.le hru).trans
              (le_mul_of_one_le_left (secondDiff_nonneg μ t u) (one_le_mul_of_one_le_of_one_le hA
                hpow))
          · have hh := (hpowers u r hu hur.le hrU).2
            refine hh.trans ?_
            gcongr; linarith
        exact he.trans ((mul_le_mul_of_nonneg_left hd' (by norm_num)).trans (by
          rw [← mul_assoc, ← mul_assoc]
          gcongr))
      · have hlarge := profileScale_large_radius μ t hU₀ hm hA hq.le hu hUr (hmin t ht)
          (fun huU => ((hpowers u U hu huU le_rfl).2).trans (by gcongr))
        have hd' := secondDiff_le_mul_abs μ t r
        rw [abs_of_nonneg hr] at hd'
        have hV : 0 ≤ V := apply_nonneg μ.val _
        calc
          _ ≤ 2 * secondDiff μ t r := he
          _ ≤ 2 * V * r := by linarith only [hd']
          _ ≤ 2 * V * ((U / m * A) * (1 + r / u) ^ q * secondDiff μ t u) := by gcongr
          _ = (2 * V * (U / m * A)) * (1 + r / u) ^ q * secondDiff μ t u := by ring
          _ ≤ _ := by gcongr
    unfold profileK
    rw [← hratio, ← hroot]
    calc
      _ ≤ s * (D * (1 + r / u) ^ q * secondDiff μ t u) :=
        mul_le_mul_of_nonneg_left hbound hspos.le
      _ = _ := by ring

end FPPCurvature
