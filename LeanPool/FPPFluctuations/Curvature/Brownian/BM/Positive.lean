/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Grid
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.GaussianGrid
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Minimum
import LeanPool.FPPFluctuations.Curvature.Profile.Positive.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Maximal
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Positive mean excess forces a nonzero limiting Gaussian variance. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

theorem bm_positive_comparison (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ R κ : ℝ, 1 ≤ R → 0 ≤ κ → 1 ≤ scaleW μ n t →
      ∀ K : ℕ, ⌈R * scaleW μ n t⌉₊ ≤ K →
      let v := Real.toNNReal (2 * κ / scaleW μ n t)
      let ρ := gaussIncrLaw (GridEdge K) v
      let V := fun z : Config 1 × (GridEdge K → ℝ) =>
        ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * scaleW μ n t}, (costField μ n t z.1 i + gridWalk z.2 i)
      Integrable V (P.prod ρ) →
      c - A * (R * κ) ^ (1 / 2 : ℝ) ≤ ∫ z, V z ∂(P.prod ρ) := by
  obtain ⟨c, hc, N, hN₂, hflat, _⟩ := flat_mean_variance_moments_of_useful F hU P hP μ hμ
  obtain ⟨H, hH, hmoment⟩ := exists_integral_gridWalkMax_rpow_le 1 le_rfl
  obtain ⟨ε, hε, hgap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 1
  refine ⟨c, 2 * H, by positivity, by positivity, N, ?_⟩
  intro n hn t ht R κ hR hκ hW K hK
  dsimp only
  intro hV
  let Q := scaleR μ n t
  let W := scaleW μ n t
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  let p := deriv (slopeCost μ) t
  let f (ω : Config 1) := (regFlat μ t p 0 n 0 ω).toReal / Q
  let v : ℝ≥0 := Real.toNNReal (2 * κ / W)
  let ρ := gaussIncrLaw (GridEdge K) v
  let k := ⌈R * W⌉₊
  let g (ξ : GridEdge K → ℝ) := gridWalkMax k ξ
  have hn₂ : 2 ≤ n := hN₂.trans hn
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (by exact_mod_cast (show 0 < n by omega))
    t).1
  have hn₀ : (0 : ℤ) ≤ n := by omega
  have hwidth : (2 : ℤ) ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg hn₀]
    exact_mod_cast hn₂
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hshape := hgap t ht
  have hp : |p| < μ.val (pt2 0 1) := hshape.trans_lt (sub_lt_self _ hε)
  obtain ⟨s, hs, _, hdual, _⟩ := dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ p hp
  rw [← (hs t).mp rfl] at hdual
  obtain ⟨_, hfInt, hfLo, _⟩ := hflat t ht' n hn 0 n 0 (by rw [sub_zero, abs_of_nonneg hn₀])
  have hf : Integrable f P := hfInt.div_const _
  have hf₀ : c ≤ ∫ ω, f ω ∂P := by
    change c ≤ ∫ ω, (regFlat μ t p 0 n 0 ω).toReal / Q ∂P
    rw [integral_div]
    exact (le_div_iff₀ hQ).mpr hfLo
  have hle : ∀ᵐ ω ∂P, ∀ i : ℤ, f ω ≤ costField μ n t ω i := by
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t p ε hε hshape n hn₂ 0]
      with ω ⟨hbot, _, _⟩
    intro i
    let j := round ((n : ℝ) * t) + i
    have hcst := regStripCost_eq_coe μ t p hwidth 0 j ω
    rw [min_eq_left hn₀, max_eq_right hn₀, regForwardCharge, ite_eq_left hn₀,
      regLinear_vtx, Int.cast_zero, sub_zero, sub_zero, ← hdual] at hcst
    have h := iInf_le (fun j => regStripCost μ t p 0 n 0 j ω) j
    change regFlat μ t p 0 n 0 ω ≤ _ at h
    rw [hcst] at h
    have hb := EReal.toReal_le_toReal h hbot.ne' (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, Int.cast_natCast, mul_comm (dualSlopeCost μ p)] at hb
    change (regFlat μ t p 0 n 0 ω).toReal / Q ≤
      ((stripTime 0 n ω (vtx 0 0) (vtx n j)).toReal - n * dualSlopeCost μ p - p * j) / Q
    apply div_le_div_of_nonneg_right _ hQ.le
    linarith only [hb]
  obtain ⟨hg, hgUp⟩ := hmoment K k hK v
  simp only [Real.rpow_one] at hg hgUp
  have hg₀ : ∫ ξ, g ξ ∂ρ ≤ 2 * H * (R * κ) ^ (1 / 2 : ℝ) := by
    have hk : (k : ℝ) ≤ 2 * (R * W) := by
      have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ R * W)
      have hRW := one_le_mul_of_one_le_of_one_le hR hW
      linarith only [hh, hRW]
    have hv : (v : ℝ) = 2 * κ / W := Real.coe_toNNReal _ (by positivity)
    have hprod : (k : ℝ) * (v : ℝ) ≤ 4 * (R * κ) := by
      rw [hv]
      refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
      field_simp [hWpos.ne']
      ring
    refine hgUp.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hprod (by norm_num)) hH.le).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity), ← Real.sqrt_eq_rpow]
    rw [show Real.sqrt (4 : ℝ) = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
    ring
  have hInt : (∫ z, f z.1 - g z.2 ∂(P.prod ρ)) ≥ c - 2 * H * (R * κ) ^ (1 / 2 : ℝ) := by
    rw [integral_sub (hf.comp_fst ρ) (hg.comp_snd P), integral_fun_fst, integral_fun_snd,
      probReal_univ, probReal_univ, one_smul, one_smul]
    exact sub_le_sub hf₀ hg₀
  refine hInt.trans (integral_mono_ae ((hf.comp_fst ρ).sub (hg.comp_snd P)) hV ?_)
  filter_upwards [(measurePreserving_fst (μ := P) (ν := ρ)).quasiMeasurePreserving.ae hle] with z hz
  let I := {i : ℤ // |(i : ℝ)| ≤ R * W}
  let : Nonempty I := ⟨⟨0, by simp only [Int.cast_zero, abs_zero]; positivity⟩⟩
  change _ ≤ ⨅ i : I, (costField μ n t z.1 i + gridWalk z.2 i)
  apply le_ciInf
  intro i
  have hki : |i.val| ≤ (k : ℤ) := by exact_mod_cast i.property.trans (Nat.le_ceil _)
  have hh := bm_abs_gridWalk_le z.2 i.val hki
  exact add_le_add (hz i) (neg_le.mpr ((neg_le_abs _).trans hh))

end FPPCurvature
