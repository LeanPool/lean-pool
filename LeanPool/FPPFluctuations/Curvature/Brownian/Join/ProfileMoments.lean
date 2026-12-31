/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Moments
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Comparison
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Tail
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Uniform moments of the profile gap from the flat tail and a prescribed horizontal trail. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem join_profileGap_moments (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ t : ℝ, |t| ≤ 5 / 4 → |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    {r c C θ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ)
    (hflat : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ b : ℝ, 1 ≤ b →
      P {ω | b * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * b ^ θ)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L m : ℕ), 1 ≤ L → 1 ≤ m → 2 ≤ m * L →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ y : ℤ,
        let q := deriv (slopeCost μ) t
        let g := fun ω => |(layeredProfile L m q ω y).toReal -
          (corLinearExit 0 ((m * L : ℕ) : ℤ) q y ω).toReal|
        Integrable (fun ω => g ω ^ r) P ∧ ∫ ω, g ω ^ r ∂P ≤ K * (m * L : ℕ) ^ r := by
  obtain ⟨D, hD, hD'⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨U, u, hUpos, hu, htrail⟩ := measure_walkCost_gt_le_of_useful F hU
  obtain ⟨MW, hMW, hw⟩ := loc_moment_of_tail hu zero_lt_one hr
  obtain ⟨MF, hMF, hf⟩ := loc_moment_of_tail hc hθ hr
  let V := |slopeCost μ 0| + (5 / 2) * μ.val (pt2 0 1)
  have hV : 0 ≤ V := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (apply_nonneg μ.val _))
  let C' := max C (Real.exp c)
  let K := 2 ^ r * (2 ^ r * ((U + V) ^ r + U * MW) + D ^ r * (C' * MF))
  have hK : 0 ≤ K := by dsimp only [K, C']; positivity
  refine ⟨K, hK, fun L m hL hm hN t ht y => ?_⟩
  let N := m * L
  let W := (N : ℝ)
  let q := deriv (slopeCost μ) t
  have hN₁ : 1 ≤ N := by omega
  have hW : 1 ≤ W := by change 1 ≤ (N : ℝ); exact_mod_cast hN₁
  have hWpos := zero_lt_one.trans_le hW
  obtain ⟨π, hπ, hlen, hup⟩ := exists_layeredProfile_le_horizontal_cost hL (m := m) q 0
  have hlen' : (π.length : ℝ) = W := by rw [hlen]
  let X (ω : Config 1) := max 0 ((walkCost ω π : ℝ) / W - U)
  have hXm : Measurable X :=
    measurable_const.max (((measurable_walkCost_real π).div_const W).sub_const U)
  have hX₀ (ω : Config 1) : 0 ≤ X ω := le_max_left _ _
  have hXt (v : ℝ) (hv : 0 ≤ v) : P {ω | v < |X ω|} ≤
      ENNReal.ofReal (U * Real.exp (-(u * v ^ (1 : ℝ)))) := by
    refine (measure_mono (t := {ω | U * π.length + (v * W) < (walkCost ω π : ℝ)}) ?_).trans ?_
    · intro ω hω
      change v < |X ω| at hω
      rw [abs_of_nonneg (hX₀ ω), lt_max_iff] at hω
      have hh := (lt_div_iff₀ hWpos).mp (lt_sub_iff_add_lt.mp (hω.resolve_left (not_lt_of_ge hv)))
      change U * (π.length : ℝ) + v * W < (walkCost ω π : ℝ)
      rw [hlen']
      linarith only [hh]
    · refine (htrail P hP π hπ (v * W) (mul_nonneg hv hWpos.le)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hUpos.le))
      rw [Real.rpow_one, hlen']
      have hh : v ≤ v * W := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW hv
      have hh' := mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left hWpos.le)) hu.le
      linarith only [hh']
  obtain ⟨hXi, hXb⟩ := hw P X hXm U hUpos.le hXt
  let Q := scaleR μ W t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hWpos t).1
  have hQW : Q ≤ D * W := by
    have hh := scaleR_le_sqrt_mul μ zero_lt_one hW t
    rw [div_one] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (hD' t ht) (Real.sqrt_nonneg W)).trans ?_)
    rw [mul_comm (Real.sqrt W)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hW)) hD.le
  let Y (ω : Config 1) := (regFlat μ t q 0 (N : ℤ) 0 ω).toReal / Q
  have hYm : Measurable Y := (regFlat_measurable μ t q 0 N 0).ereal_toReal.div_const _
  have hYt (v : ℝ) (hv : 0 ≤ v) : P {ω | v < |Y ω|} ≤
      ENNReal.ofReal (C' * Real.exp (-(c * v ^ θ))) := by
    by_cases h : 1 ≤ v
    · refine (measure_mono (t := {ω | v * Q < |(regFlat μ t q 0 (N : ℤ) 0 ω).toReal|}) ?_).trans
        ((hflat t ht N hN₁ v h).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))))
      intro ω hω
      change v < |(regFlat μ t q 0 (N : ℤ) 0 ω).toReal / Q| at hω
      rw [abs_div, abs_of_pos hQ] at hω
      exact (lt_div_iff₀ hQ).mp hω
    · calc
        _ ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          calc
            _ = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
              have hh := Real.rpow_le_one hv (le_of_not_ge h) hθ.le
              nlinarith only [mul_le_mul_of_nonneg_left hh hc.le])) (Real.exp_nonneg _)
              ((Real.exp_nonneg _).trans (le_max_right _ _)))
  obtain ⟨hYi, hYb⟩ := hf P Y hYm C' ((Real.exp_nonneg _).trans (le_max_right _ _)) hYt
  let g (ω : Config 1) := |(layeredProfile L m q ω 0).toReal -
      (corLinearExit 0 (N : ℤ) q 0 ω).toReal|
  have hg := join_measurable_profileGap hN₁ μ t q 0
  have hA := rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ (hgap t ht) N hN 0
  have hdom : ∀ᵐ ω ∂P, g ω ≤ W * ((U + V + X ω) + D * |Y ω|) := by
    filter_upwards [hA] with ω ⟨hbot, htop, _⟩
    have hcor := corLinearExit_eq_regFlat_add μ t q N hN₁ 0 ω
    have hcb : ⊥ < corLinearExit 0 (N : ℤ) q 0 ω := by
      rw [hcor, EReal.bot_lt_add_iff]
      exact ⟨hbot, EReal.bot_lt_coe _⟩
    have hct : corLinearExit 0 (N : ℤ) q 0 ω < ⊤ := by
      rw [hcor]
      exact EReal.add_lt_top htop.ne (EReal.coe_ne_top _)
    have hcl := join_corLinearExit_le_layeredProfile (m := m) (zero_lt_one.trans_le hL) q ω 0
    have hlt : layeredProfile L m q ω 0 ≠ ⊥ := ne_bot_of_le_ne_bot hcb.ne' hcl
    have hlo := EReal.toReal_le_toReal hcl hcb.ne' (layeredProfile_lt_top hL hm q ω 0).ne
    have hhi := EReal.toReal_le_toReal (hup ω) hlt (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hhi
    have hcor' := congrArg EReal.toReal hcor
    rw [EReal.toReal_add htop.ne hbot.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe] at hcor'
    have hcharge := profileRoot_abs_unit_charge_le μ t ht
    change |slopeCost μ t * (↑((1 : ℤ) - 0) : ℝ) +
      q * ((↑((0 : ℤ) - 0) : ℝ) - t * ↑((1 : ℤ) - 0))| ≤ V at hcharge
    simp only [sub_zero, Int.cast_one, Int.cast_zero, mul_one, zero_sub, mul_neg,
      ← sub_eq_add_neg] at hcharge
    have hWc := mul_le_mul_of_nonneg_left hcharge hWpos.le
    have hYeq : Q * |Y ω| = |(regFlat μ t q 0 (N : ℤ) 0 ω).toReal| := by
      change Q * |(regFlat μ t q 0 (N : ℤ) 0 ω).toReal / Q| = _
      rw [abs_div, abs_of_pos hQ]
      field_simp [hQ.ne']
    have hYY := mul_le_mul_of_nonneg_right hQW (abs_nonneg (Y ω))
    have hXhi : (walkCost ω π : ℝ) ≤ W * (U + X ω) := by
      have hx := le_max_right 0 ((walkCost ω π : ℝ) / W - U)
      have hh : (walkCost ω π : ℝ) / W ≤ U + X ω := by change _ ≤ U + max 0 _; linarith only [hx]
      rw [mul_comm]
      exact (div_le_iff₀ hWpos).mp hh
    dsimp only [g]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), hcor']
    change (layeredProfile L m q ω 0).toReal -
      ((regFlat μ t q 0 (N : ℤ) 0 ω).toReal + W * (slopeCost μ t - q * t)) ≤ _
    have hlc := mul_le_mul_of_nonneg_left (neg_abs_le (slopeCost μ t - q * t)) hWpos.le
    nlinarith only [hhi, hXhi, hWc, hYeq, hYY, hlc, neg_abs_le ((regFlat μ t q 0 (N : ℤ) 0
      ω).toReal)]
  let R (ω : Config 1) := W ^ r * (2 ^ r *
    (2 ^ r * ((U + V) ^ r + |X ω| ^ r) + D ^ r * |Y ω| ^ r))
  have hRi : Integrable R P := ((((integrable_const _).add hXi).const_mul _).add
    (hYi.const_mul _)).const_mul _ |>.const_mul _
  have hgr : ∀ᵐ ω ∂P, g ω ^ r ≤ R ω := by
    filter_upwards [hdom] with ω hω
    refine (Real.rpow_le_rpow (abs_nonneg _) hω hr.le).trans ?_
    rw [Real.mul_rpow hWpos.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_lhs => rw [← abs_of_nonneg (hX₀ ω)]
    refine (join_rpow_add_le (show 0 ≤ U + V + |X ω| by positivity)
      (show 0 ≤ D * |Y ω| by positivity) hr.le).trans ?_
    rw [Real.mul_rpow hD.le (abs_nonneg (Y ω))]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (join_rpow_add_le (add_nonneg hUpos.le hV) (abs_nonneg (X ω)) hr.le) le_rfl) (by
        positivity)
  have hgi : Integrable (fun ω => g ω ^ r) P := hRi.mono' (hg.pow_const r).aestronglyMeasurable
    (hgr.mono fun ω hω => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hω)
  have hmean : ∫ ω, g ω ^ r ∂P ≤ K * W ^ r := by
    refine (integral_mono_ae hgi hRi hgr).trans ?_
    dsimp only [R]
    rw [integral_const_mul, integral_const_mul]
    have hiX : Integrable (fun ω => (U + V) ^ r + |X ω| ^ r) P :=
      (integrable_const _).add hXi
    rw [integral_add (hiX.const_mul (2 ^ r)) (hYi.const_mul (D ^ r))]
    rw [integral_const_mul, integral_const_mul, integral_add (integrable_const ((U + V) ^ r)) hXi,
      integral_const, probReal_univ, one_smul, mul_comm K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hXb) (by positivity))
      (mul_le_mul_of_nonneg_left hYb (by positivity))) (by positivity)) (by positivity)
  let T := translate (vtx 0 y)
  have hT : MeasurePreserving T P P := IsIIDWeights.measurePreserving_translate hP _
  let gy (ω : Config 1) := |(layeredProfile L m q ω y).toReal -
    (corLinearExit 0 (N : ℤ) q y ω).toReal|
  change Integrable (fun ω => gy ω ^ r) P ∧ ∫ ω, gy ω ^ r ∂P ≤ K * W ^ r
  have he : gy = g ∘ T := funext (join_profileGap_translate hL q y)
  rw [he]
  refine ⟨(hT.integrable_comp hgi.aestronglyMeasurable).mpr hgi, ?_⟩
  have ha : AEStronglyMeasurable (fun ω => g ω ^ r) (P.map T) := by rw [hT.map_eq]; exact
    hgi.aestronglyMeasurable
  change (∫ ω, g (T ω) ^ r ∂P) ≤ _
  rw [← integral_map hT.measurable.aemeasurable ha, hT.map_eq]
  exact hmean

end FPPCurvature
