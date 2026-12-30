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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Curvature.Contact.Tilt.Close
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Half.Comparison
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Strict.Useful
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.Lattice.Classical.BumpPassage
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorSavings.Trials
import LeanPool.FPPFluctuations.Lattice.RegLocal.Point
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Strict comparison and concentration give a short geodesic with many heavy edges (pl:534–540). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
  FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem tilt_eventually_error (M C : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
        C * (Real.sqrt 32 * Real.sqrt n + 8) ≤ n ^ (3 / 5 : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have hroot := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hpow := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)
  have hlim := (((hlog.const_mul (2 * M)).add
    (hroot.const_mul (2 * M * Real.log 6 + C * Real.sqrt 32))).add (hpow.const_mul (8 * C)))
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with n hn hn₀
  have hd := Real.rpow_pos_of_pos hn₀ (3 / 5 : ℝ)
  rw [← one_mul (n ^ (3 / 5 : ℝ)), ← div_le_iff₀ hd]
  have hratio : Real.sqrt n / n ^ (3 / 5 : ℝ) = n ^ (-(1 / 10) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn₀]
    norm_num
  have hinv (a : ℝ) : (n ^ a)⁻¹ = n ^ (-a) := (Real.rpow_neg hn₀.le a).symm
  have he : (M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
      C * (Real.sqrt 32 * Real.sqrt n + 8)) / n ^ (3 / 5 : ℝ) =
      2 * M * (Real.log n / n ^ (1 / 10 : ℝ)) +
        (2 * M * Real.log 6 + C * Real.sqrt 32) * n ^ (-(1 / 10) : ℝ) +
          8 * C * n ^ (-(3 / 5) : ℝ) := by
    rw [show Real.log n / n ^ (1 / 10 : ℝ) = Real.log n * n ^ (-(1 / 10) : ℝ) by
      rw [div_eq_mul_inv, hinv], ← hratio, ← hinv (3 / 5 : ℝ)]
    simp only [div_eq_mul_inv]
    ring
  exact he.trans_le hn.le

private theorem tilt_error_le {M C n r : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ 4 * n)
    (herror : M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
      C * (Real.sqrt 32 * Real.sqrt n + 8) ≤ n ^ (3 / 5 : ℝ)) :
    M * Real.sqrt r * Real.log (2 + r) + C * (Real.sqrt (r * 8) + 8) ≤ n ^ (3 / 5 : ℝ) := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hsqrt : Real.sqrt r ≤ 2 * Real.sqrt n := by
    convert Real.sqrt_le_sqrt hrn using 1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num)] <;> norm_num]
  have hlog : Real.log (2 + r) ≤ Real.log 6 + Real.log n := by
    rw [← Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hn₀.ne']
    apply Real.log_le_log (by positivity)
    linarith only [hn, hrn]
  have h₁ := mul_le_mul
    (mul_le_mul_of_nonneg_left hsqrt hM) hlog
    (Real.log_nonneg (by linarith only [hr] : 1 ≤ 2 + r))
    (mul_nonneg hM (mul_nonneg (by norm_num) (Real.sqrt_nonneg n)))
  have hsqrt' : Real.sqrt (r * 8) ≤ Real.sqrt 32 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_le_sqrt (by linarith only [hrn])
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hsqrt' (le_refl (8 : ℝ))) hC
  exact (add_le_add h₁ h₂).trans herror

private theorem tilt_eventually_scales {c k C A : ℝ} (hc : 0 < c) (hk : 0 < k) (hA : 0 < A) :
    ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ n ^ (3 / 5 : ℝ) ≤ c * n / 16 ∧
      C * Real.exp (-(k * (A * n))) ≤ 1 / 4 := by
  have hsub := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have harg : Tendsto (fun n : ℝ => -(k * (A * n))) atTop atBot := by
    convert tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (mul_pos hk hA)) using 1
    ext n
    simp only [Function.comp_apply, id_eq]
    ring
  have htail : Tendsto (fun n : ℝ => C * Real.exp (-(k * (A * n)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp harg).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hsub.eventually (gt_mem_nhds (show 0 < c / 16 by positivity)),
    htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn hs ht
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  refine ⟨hn, ?_, ht.le⟩
  have he : n ^ (3 / 5 : ℝ) / n = n ^ (-(2 / 5) : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one n]
    rw [← Real.rpow_sub hn₀]
    norm_num
  have hh := (div_le_iff₀ hn₀).mp (he.trans_le hs.le)
  linarith only [hh]

private theorem tilt_heavy_event_measurable (w : Vertex 1) (v : ℝ≥0) (length heavy cost : ℝ) :
    MeasurableSet {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
      walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ length ∧
      heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost} := by
  classical
  have heq : {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
      walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ length ∧
      heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost} =
      ⋃ γ : (latticeGraph 1).Walk 0 w, {ω | γ.IsPath ∧
        walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ length ∧
        heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun γ => ?_
  have hheavy : Measurable (fun ω : Config 1 => (heavyCount v ω γ : ℝ)) := by
    have hh := ((measurable_walkCost γ).coe_nnreal_real.comp
      (measurable_bumpConfig v)).sub (measurable_walkCost γ).coe_nnreal_real
    convert hh using 1
    ext ω
    change (heavyCount v ω γ : ℝ) = (walkCost (bumpConfig v ω) γ : ℝ) - walkCost ω γ
    rw [walkCost_bumpConfig]
    ring
  exact (MeasurableSet.const _).inter ((measurableSet_eq_fun (measurable_walkCost γ)
    (measurable_passageTime 0 w)).inter ((MeasurableSet.const _).inter
      ((measurableSet_le measurable_const hheavy).inter
        (measurableSet_le (measurable_walkCost γ).coe_nnreal_real measurable_const))))

private theorem tilt_exp_neg_eight : ENNReal.ofReal (Real.exp (-8)) ≤ ENNReal.ofReal (1 / 8) := by
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 8)]
  linarith only [Real.add_one_le_exp 8]

/-- Useful laws give cheap, short geodesics with a positive density of heavy edges (pl:534–540). -/
theorem exists_heavy_geodesic_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧
    ∃ C₀ c₂ : ℝ, 0 < C₀ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ,
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ∀ n : ℕ, N₀ ≤ n → ∀ w : Vertex 1, (n : ℝ) / 4 ≤ ‖point w‖ → ‖point w‖ ≤ 4 * n →
        (2 : ℝ≥0∞)⁻¹ ≤ P {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
          walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ C₀ * n ∧
          c₂ * n ≤ (heavyCount v ω γ : ℝ) ∧
          (walkCost ω γ : ℝ) ≤ μ.val (point w) + (n : ℝ) ^ (3 / 5 : ℝ)} := by
  have hW := hU.assumptionW
  obtain ⟨v, hv, htail, c, hc, hcmp⟩ := exists_strictComparison_of_useful F hU
  obtain ⟨a, k, K, ha, hk, hK, hcheap⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨Cp, hCp, hconcp⟩ := measure_abs_passageTime_bumpConfig_sub_integral_gt_le F hW v
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨_, _, hmeanp⟩ := integral_passageTime_bumpConfig_sub_timeConstant_bounds F hW v
  let B := 2 * weightMean F
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (weightMean_nonneg F)
  let A := (4 * B + 2) / a
  have hA : 0 < A := div_pos (by linarith only [hB]) ha
  have haA : a * A = 4 * B + 2 := by dsimp only [A]; field_simp
  have hscales := (tilt_eventually_scales (C := K) hc hk hA).and
    ((tilt_eventually_error M C).and (tilt_eventually_error 0 Cp))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hscales)
  refine ⟨v, hv, htail, A, c / 8, hA, by positivity, N, ?_⟩
  intro P _ hP μ hμ n hn w hw₁ hw₂
  obtain ⟨⟨hn₁, hsmall, hlengthTail⟩, herr, herrp⟩ := hN n hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hw : w ≠ 0 := by
    rintro rfl
    rw [point_zero, norm_zero] at hw₁
    linarith only [hw₁, hn₀]
  obtain ⟨μp, hμp⟩ := exists_isTimeConstant_map_bumpConfig F hW P hP v
  have hgap := (hcmp P hP μ μp hμ hμp w.1 (w.2 0)).1
  have hpoint : point w = pt2 w.1 (w.2 0) := by
    simpa only [point_zero, sub_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero]
      using regLocal_point_sub_eq_pt2 0 w
  rw [← hpoint] at hgap
  let r := ‖point w‖
  let e := (n : ℝ) ^ (3 / 5 : ℝ)
  let m := ∫ ω, (passageTime ω 0 w : ℝ) ∂P
  let mp := ∫ ω, (passageTime (bumpConfig v ω) 0 w : ℝ) ∂P
  let D := {ω | C * (Real.sqrt (r * 8) + 8) < |(passageTime ω 0 w : ℝ) - m|}
  let Dp := {ω | Cp * (Real.sqrt (r * 8) + 8) < |(passageTime (bumpConfig v ω) 0 w : ℝ) - mp|}
  let l := ⌈A * (n : ℝ)⌉₊
  let J := {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk 0 y), γ.IsPath ∧ l ≤ γ.length ∧
    (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hm := (hmean P hP μ hμ 0 w hw.symm).2
  have hmp := (hmeanp P hP μp hμp 0 w hw.symm).1
  rw [point_zero, sub_zero] at hm hmp
  have hupper : m + C * (Real.sqrt (r * 8) + 8) ≤ μ.val (point w) + e := by
    have hh := tilt_error_le hM.le hC.le hn₁ (norm_nonneg _) hw₂ herr
    change m ≤ μ.val (point w) + M * Real.sqrt r * Real.log (2 + r) at hm
    change _ ≤ μ.val (point w) + (n : ℝ) ^ (3 / 5 : ℝ)
    linarith only [hh, hm]
  have hlower : μp.val (point w) - e ≤ mp - Cp * (Real.sqrt (r * 8) + 8) := by
    have hh := tilt_error_le (M := 0) le_rfl hCp.le hn₁ (norm_nonneg _) hw₂ herrp
    simp only [zero_mul, zero_add] at hh
    change μp.val (point w) ≤ mp at hmp
    dsimp only [e]
    linarith only [hh, hmp]
  have hD : P D ≤ ENNReal.ofReal (1 / 8) := by
    have hh := hconc P hP 0 w hw.symm 8 (by norm_num)
    rw [point_zero, sub_zero] at hh
    exact hh.trans tilt_exp_neg_eight
  have hDp : P Dp ≤ ENNReal.ofReal (1 / 8) := by
    have hh := hconcp P hP 0 w hw.symm 8 (by norm_num)
    rw [point_zero, sub_zero] at hh
    exact hh.trans tilt_exp_neg_eight
  have hJ : P J ≤ ENNReal.ofReal (1 / 4) := by
    refine (hcheap P hP 0 l).trans (ENNReal.ofReal_le_ofReal (?_ : K * Real.exp (-(k * l)) ≤ 1 / 4))
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hK.le).trans hlengthTail
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hk.le
  let G := {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
    walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ A * n ∧
    c / 8 * n ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ μ.val (point w) + e}
  apply corSavings_measure_half_of_compl (tilt_heavy_event_measurable w v _ _ _)
  have hae := CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP
  have hsub : Gᶜ ≤ᵐ[P] D ∪ (Dp ∪ J) := by
    filter_upwards [hae] with ω hω hbad
    by_contra h
    have hωD : ω ∉ D := fun hh => h (Or.inl hh)
    have hωDp : ω ∉ Dp := fun hh => h (Or.inr (Or.inl hh))
    have hωJ : ω ∉ J := fun hh => h (Or.inr (Or.inr hh))
    obtain ⟨γ, hγ, hgeo⟩ := hω 0 w
    have hdev : |(passageTime ω 0 w : ℝ) - m| ≤ C * (Real.sqrt (r * 8) + 8) :=
      le_of_not_gt hωD
    have hdevp : |(passageTime (bumpConfig v ω) 0 w : ℝ) - mp| ≤ Cp * (Real.sqrt (r * 8) + 8) :=
      le_of_not_gt hωDp
    have hcost : (walkCost ω γ : ℝ) ≤ μ.val (point w) + e := by
      rw [hgeo]
      linarith only [(le_abs_self _).trans hdev, hupper]
    have hplus : μp.val (point w) - e ≤ (passageTime (bumpConfig v ω) 0 w : ℝ) := by
      linarith only [(neg_le_abs _).trans hdevp, hlower]
    have hheavy := passageTime_bumpConfig_sub_walkCost_le_heavyCount v ω γ
    have hnorm := mul_le_mul_of_nonneg_left hw₁ hc.le
    have hlen : (γ.length : ℝ) ≤ A * n := by
      by_contra! hlong
      apply hωJ
      have hl : l ≤ γ.length := Nat.ceil_le.mpr hlong.le
      have hμw := tilt_timeConstant_le F hU.exp_moment P hP μ hμ w
      have he : e ≤ n := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (3 / 5 : ℝ) ≤
        1) |>.trans_eq
        (Real.rpow_one _)
      have hcost' : (walkCost ω γ : ℝ) ≤ (4 * B + 1) * n := by
        change μ.val (point w) ≤ B * r at hμw
        linarith only [hcost, hμw, he, mul_le_mul_of_nonneg_left hw₂ hB]
      refine ⟨w, γ, hγ, hl, hcost'.trans ?_⟩
      calc
        _ ≤ (4 * B + 2) * n := by linarith only [hn₀]
        _ = a * (A * n) := (congrArg (fun t : ℝ => t * n) haA.symm).trans (mul_assoc _ _ _)
        _ ≤ a * γ.length := mul_le_mul_of_nonneg_left hlong.le ha.le
    apply hbad
    refine ⟨γ, hγ, hgeo, hlen, ?_, hcost⟩
    change e ≤ c * n / 16 at hsmall
    linarith only [hcost, hplus, hheavy, hgap, hnorm, hsmall]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hD ((measure_union_le _ _).trans (add_le_add hDp hJ))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 8 + 1 / 4),
    show (1 / 8 : ℝ) + (1 / 8 + 1 / 4) = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end FPPCurvature
