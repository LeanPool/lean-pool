/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.Symm
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The mean strip metric has a uniform sublinear shape error at bounded slopes. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem same_expected_strip_error
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {b : ℝ} (hb : 0 < b) (hexp : Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    {n : ℕ} (hn : 2 ≤ n) (y : ℤ)
    (U : ℝ) (hy : |(y : ℝ)| ≤ U * n) {e Q : ℝ} (he : 0 ≤ e) (hQ : 0 ≤ Q)
    (hcomp : P {ω | (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) +
          ENNReal.ofReal e < stripTime 0 n ω (vtx 0 0) (vtx n y)} ≤ ENNReal.ofReal Q) :
    let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
    (∫ ω, powEndpointTime n ω 0 y ∂P) ≤
      (∫ ω, (passageTime ω (vtx 0 0) (vtx n y) : ℝ) ∂P) +
      e + ((Real.log M / b) * ((U + 2) * n) * Q + b⁻¹) := by
  let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
  let Free (ω : Config 1) := (passageTime ω (vtx 0 0) (vtx n y) : ℝ)
  let S (ω : Config 1) := powEndpointTime n ω 0 y
  let E := {ω | (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) +
          ENNReal.ofReal e < stripTime 0 n ω (vtx 0 0) (vtx n y)}
  have hE : MeasurableSet E := measurableSet_lt ((measurable_passageTime _
    _).coe_nnreal_ennreal.add_const _)
    (measurable_stripTime _ _ _ _)
  have hM : 1 ≤ M := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const (1 : ℝ)) hexp (fun x => Real.one_le_exp (by positivity))
  obtain ⟨γ, hγ, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le
    (by exact_mod_cast hn : (0 : ℤ) + 2 ≤ (n : ℤ))
    (show InStrip 0 n (vtx 0 0) from ⟨le_rfl, Int.natCast_nonneg n⟩)
    (show InStrip 0 n (vtx n y) from ⟨Int.natCast_nonneg n, le_rfl⟩)
  have hlen' : (γ.length : ℝ) ≤ (U + 2) * n := by
    have hh : ((l1Norm (vtx n y - vtx 0 0) : ℕ) : ℝ) = n + |(y : ℝ)| := by
      have he : ((l1Norm (vtx n y - vtx 0 0) : ℕ) : ℤ) = n + |y| := by
        simp only [l1Norm, Nat.cast_add, Int.natCast_natAbs, Fin.sum_univ_one]
        change |(n : ℤ) - 0| + |y - 0| = _
        rw [sub_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast he
    have hh' : (γ.length : ℝ) ≤ (l1Norm (vtx n y - vtx 0 0) : ℝ) + 2 := by exact_mod_cast hlen
    rw [hh] at hh'
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hh', hy, hnr]
  let R : ℝ := Real.log M / b * γ.length
  have hR : 0 ≤ R := mul_nonneg (div_nonneg (Real.log_nonneg hM) hb.le) (Nat.cast_nonneg _)
  let W (ω : Config 1) := Real.exp (-b * R) * Real.exp (b * (walkCost ω γ : ℝ))
  have hW : Integrable W P := (IsIIDWeights.integrable_exp_mul_walkCost hP γ
    hpath.isTrail.edges_nodup hexp).const_mul _
  have hWint : (∫ ω, W ω ∂P) = 1 := by
    change (∫ ω, Real.exp (-b * R) * Real.exp (b * (walkCost ω γ : ℝ)) ∂P) = 1
    rw [integral_const_mul]
    change Real.exp (-b * R) * mgf (fun ω => (walkCost ω γ : ℝ)) P b = 1
    rw [IsIIDWeights.mgf_walkCost hP γ hpath.isTrail.edges_nodup]
    change Real.exp (-b * R) * M ^ γ.length = 1
    have harg : -b * R = -(Real.log M * γ.length) := by dsimp [R]; field_simp
    rw [harg, Real.exp_neg, mul_comm (Real.log M), Real.exp_natCast_mul,
      Real.exp_log (zero_lt_one.trans_le hM), inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le
        hM).ne')]
  have hF := integrable_coe_of_exp hb hexp
  have hT : Integrable Free P := IsIIDWeights.integrable_passageTime hP hF _ _
  have hS : Integrable S P := pow_integrable_stripTime_toReal F hF P hP hn 0 y
  have hI : Integrable (E.indicator (fun _ => R)) P := (integrable_const _).indicator hE
  have hdom (ω : Config 1) : S ω ≤ (Free ω + e) + E.indicator (fun _ => R) ω + b⁻¹ * W ω := by
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      have hwalk : S ω ≤ (walkCost ω γ : ℝ) := by
        simpa only [S, powEndpointTime, ENNReal.coe_toReal] using
          ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω γ hγ)
      have hxp : b * ((walkCost ω γ : ℝ) - R) ≤ W ω := by
        dsimp only [W]
        rw [← Real.exp_add, show -b * R + b * (walkCost ω γ : ℝ) =
          b * ((walkCost ω γ : ℝ) - R) by ring]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hh : (walkCost ω γ : ℝ) - R ≤ b⁻¹ * W ω := by
        rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
        exact hxp
      linarith only [hwalk, hh, NNReal.coe_nonneg (passageTime ω (vtx 0 0) (vtx n y)), he]
    · rw [indicator_of_notMem hw, add_zero]
      have hle : stripTime 0 n ω (vtx 0 0) (vtx n y) ≤
          (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) + ENNReal.ofReal e := le_of_not_gt hw
      have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
        ENNReal.ofReal_ne_top⟩) hle
      rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal he] at hh
      exact hh.trans (le_add_of_nonneg_right (by dsimp [W]; positivity))
  have hmean := integral_mono hS (((hT.add (integrable_const e)).add hI).add (hW.const_mul b⁻¹))
    hdom
  rw [integral_add' (((hT.add (integrable_const e)).add hI)) (hW.const_mul _),
    integral_add' (hT.add (integrable_const e)) hI, integral_add' hT (integrable_const e),
    integral_const_mul, hWint, integral_indicator_const R hE] at hmean
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hmean
  have hprob : P.real E ≤ Q :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P E) hQ).mp hcomp
  have hR' : R ≤ (Real.log M / b) * ((U + 2) * n) :=
    mul_le_mul_of_nonneg_left hlen' (div_nonneg (Real.log_nonneg hM) hb.le)
  linarith only [hmean, mul_le_mul hR' hprob (by positivity : 0 ≤ P.real E)
    (hR.trans hR')]

/-- The sublinear mean error at slopes in a fixed interior derivative band. -/
theorem same_mean_error_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
            μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ y : ℤ,
      |deriv (slopeCost μ) ((y : ℝ) / n)| ≤ μ.val (pt2 0 1) - κ →
      |(∫ ω, powEndpointTime n ω 0 y ∂P) - n * slopeCost μ ((y : ℝ) / n)| ≤
        B * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ
    (by norm_num) hC1 (timeConstant_refl F P hP μ hμ) κ hκ
  obtain ⟨D, hD, hmean⟩ := integral_passageTime_sub_timeConstant_bounds_of_useful F hU
  obtain ⟨A, hA, ht⟩ := h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨Q, hQ, hcomp⟩ := ht 1
  obtain ⟨b, hb, hmoment⟩ := hU.exp_moment
  let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
  have hlogT := Real.log_nonneg (show 1 ≤ T + 2 by linarith only [hT])
  let B := D * (Real.sqrt (T + 2) * (Real.log (T + 2) + 1)) + A + |Real.log M / b| * (T + 2) * Q +
    b⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall₁ := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto
    hnat).bound zero_lt_one
  have hsmall₂ := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 2 / 3)).comp_tendsto
    hnat).bound zero_lt_one
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall₁, hsmall₂,
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1] with n hn hlog hlogA hlogone
  refine ⟨hn, fun y hyd => ?_⟩
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  have hxy : vtx 0 0 ≠ vtx n y := by
    intro he
    have hh := congrArg Prod.fst he
    change (0 : ℤ) = n at hh
    omega
  have hp : point (vtx n y) - point (vtx 0 0) = pt2 (n : ℝ) (y : ℝ) := by
    simpa only [zero_add, Int.cast_natCast] using pow_point_vtx_sub (n : ℤ) y 0
  have hshape : μ.val (point (vtx n y) - point (vtx 0 0)) = n * slopeCost μ ((y : ℝ) / n) := by
    rw [hp, ← norm_point_vtx_eq_mul_slopeCost μ n (by omega) y]
    congr 1
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ _ _ hxy
  rw [hshape] at hlo hhi
  have hy : |(y : ℝ)| ≤ T * n := by
    have hh := (hslope _ hyd).2 _ rfl
    rwa [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀] at hh
  have hdiff : ‖point (vtx n y) - point (vtx 0 0)‖ ≤ (1 + T) * n := by
    rw [hp]
    exact (pow_norm_pt2_le _ _).trans (by rw [abs_of_pos hn₀, add_mul, one_mul]; linarith only [hy])
  have hroot : Real.sqrt ‖point (vtx n y) - point (vtx 0 0)‖ ≤
      Real.sqrt (T + 2) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ T + 2)]
    exact Real.sqrt_le_sqrt (hdiff.trans (by linarith only [show 0 ≤ (n : ℝ) by positivity]))
  have hlog' : Real.log (2 + ‖point (vtx n y) - point (vtx 0 0)‖) ≤
      (Real.log (T + 2) + 1) * Real.log n := by
    calc
      _ ≤ Real.log ((T + 2) * n) :=
        Real.log_le_log (by positivity) (by linarith only [hn₂, hdiff])
      _ = Real.log (T + 2) + Real.log n := Real.log_mul (by positivity) hn₀.ne'
      _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add_left (le_mul_of_one_le_right hlogT hlogone) _
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.log_nonneg hn₁), abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hlog hlogA
  have hlogA' : Real.log n ^ A ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    simpa only [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn₁) _)] using hlogA
  have hshapeerr : D * Real.sqrt ‖point (vtx n y) - point (vtx 0 0)‖ *
      Real.log (2 + ‖point (vtx n y) - point (vtx 0 0)‖) ≤
      (D * (Real.sqrt (T + 2) * (Real.log (T + 2) + 1))) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ D * (Real.sqrt (T + 2) * Real.sqrt n) * ((Real.log (T + 2) + 1) * Real.log n) := by
        gcongr
        exact Real.log_nonneg (by linarith only [norm_nonneg (point (vtx n y) - point (vtx 0 0))])
      _ ≤ D * (Real.sqrt (T + 2) * Real.sqrt n) * ((Real.log (T + 2) + 1) * (n : ℝ) ^ (1 / 6 : ℝ))
        := by gcongr
      _ = _ := by
        rw [Real.sqrt_eq_rpow (n : ℝ), show D * (Real.sqrt (T + 2) * (n : ℝ) ^ (1 / 2 : ℝ)) *
          ((Real.log (T + 2) + 1) * (n : ℝ) ^ (1 / 6 : ℝ)) =
          D * (Real.sqrt (T + 2) * (Real.log (T + 2) + 1)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1
            / 6 : ℝ)) by ring,
          ← Real.rpow_add hn₀]
        norm_num
  have hc := hcomp n hn 0 0 y (by simpa only [Int.cast_zero, sub_zero] using hyd)
  simp only [zero_add] at hc
  have hstrip := same_expected_strip_error F P hP hb hmoment hn y T hy
    (show 0 ≤ A * Real.log n ^ A from mul_nonneg hA.le (Real.rpow_nonneg (Real.log_nonneg hn₁) _))
    (show 0 ≤ Q * (n : ℝ) ^ (-1 : ℝ) by positivity) hc
  have hF := integrable_coe_of_exp hb hmoment
  have hle := integral_mono
    (IsIIDWeights.integrable_passageTime hP hF (vtx 0 0) (vtx n y))
    (pow_integrable_stripTime_toReal F hF P hP hn 0 y) (fun ω => by
      have hne := (stripTime_lt_top (by exact_mod_cast hn) ω
        (show InStrip 0 n (vtx 0 0) from ⟨le_rfl, Int.natCast_nonneg n⟩)
        (show InStrip 0 n (vtx n y) from ⟨Int.natCast_nonneg n, le_rfl⟩)).ne
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hne
        (passageTime_le_stripTime 0 n ω (vtx 0 0) (vtx n y)))
  change (∫ ω, (passageTime ω (vtx 0 0) (vtx n y) : ℝ) ∂P) ≤
    ∫ ω, powEndpointTime n ω 0 y ∂P at hle
  rw [abs_of_nonneg (sub_nonneg.mpr (hlo.trans hle))]
  change _ ≤ _ + _ + (Real.log M / b * ((T + 2) * (n : ℝ)) *
    (Q * (n : ℝ) ^ (-1 : ℝ)) + b⁻¹) at hstrip
  rw [Real.rpow_neg_one] at hstrip
  have hconst : Real.log M / b * ((T + 2) * (n : ℝ)) * (Q * (n : ℝ)⁻¹) ≤ |Real.log M / b| * (T + 2)
    * Q := by
    rw [show Real.log M / b * ((T + 2) * (n : ℝ)) * (Q * (n : ℝ)⁻¹) =
      Real.log M / b * ((T + 2) * Q) by field_simp]
    rw [mul_assoc |Real.log M / b|]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hone : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  dsimp only [B]
  rw [add_mul, add_mul, add_mul]
  linarith only [hstrip, hhi, hshapeerr, hconst,
    mul_le_mul_of_nonneg_left hlogA' hA.le,
    mul_le_mul_of_nonneg_left hone (show 0 ≤ |Real.log M / b| * (T + 2) * Q by positivity),
    mul_le_mul_of_nonneg_left hone (show 0 ≤ b⁻¹ by positivity)]

end FPPCurvature
