/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorSavings.Cover
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.CorSavings.Trials
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw

/-! The short heavy geodesic and the local shape tests of power.tex, lines 687–692. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- All short pairs in the box satisfy the local shape estimate. -/
@[expose] def powRateShape (μ : PtNorm 1) (S : Finset (Vertex 1)) (s : ℝ)
    (ω : Config 1) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ‖point y - point x‖ ≤ 4 * s →
    |(passageTime ω x y : ℝ) - μ.val (point y - point x)| ≤ s ^ (3 / 4 : ℝ)

/-- The initial event retains an actual minimizer and its finite box tests. -/
@[expose] def powRateGeodesics (μ : PtNorm 1) (S : Finset (Vertex 1)) (s : ℝ)
    (w : Vertex 1) (v : ℝ≥0) (length heavy cost : ℝ) : Set (Config 1) :=
  {ω | powRateShape μ S s ω ∧ ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
    walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ length ∧
    heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost}

private theorem powRateGeodesics_measurable (μ : PtNorm 1) (S : Finset (Vertex 1)) (s : ℝ)
    (w : Vertex 1) (v : ℝ≥0) (length heavy cost : ℝ) :
    MeasurableSet (powRateGeodesics μ S s w v length heavy cost) := by
  classical
  have hshape : MeasurableSet {ω | powRateShape μ S s ω} := by
    simp only [powRateShape, ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le
          (continuous_abs.measurable.comp ((measurable_passageTime x y).coe_nnreal_real.sub
            (measurable_const (a := μ.val (point y - point x))))) measurable_const
  have hpaths : MeasurableSet (⋃ γ : (latticeGraph 1).Walk 0 w,
      {ω | γ.IsPath ∧ walkCost ω γ = passageTime ω 0 w ∧ (γ.length : ℝ) ≤ length ∧
        heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost}) := by
    apply MeasurableSet.iUnion
    intro γ
    have hh := ((measurable_walkCost γ).coe_nnreal_real.comp
      (measurable_bumpConfig v)).sub (measurable_walkCost γ).coe_nnreal_real
    have he : Measurable (fun ω : Config 1 => (heavyCount v ω γ : ℝ)) := by
      convert hh using 1
      ext ω
      change (heavyCount v ω γ : ℝ) = (walkCost (bumpConfig v ω) γ : ℝ) - walkCost ω γ
      rw [walkCost_bumpConfig]
      ring
    exact (MeasurableSet.const _).inter
      ((measurableSet_eq_fun (measurable_walkCost γ) (measurable_passageTime 0 w)).inter
        ((MeasurableSet.const _).inter ((measurableSet_le measurable_const he).inter
          (measurableSet_le (measurable_walkCost γ).coe_nnreal_real measurable_const))))
  convert hshape.inter hpaths using 1
  ext ω
  simp only [powRateGeodesics, mem_ofPred_eq, mem_inter_iff, mem_iUnion]

private theorem powRate_eventual_cost (M C : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
        C * (Real.sqrt 16 * Real.sqrt n + 4) ≤ n ^ (3 / 5 : ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have h₃ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)
  have hh := ((((h₁.const_mul (2 * M)).add
    (h₂.const_mul (2 * M * Real.log 6 + C * Real.sqrt 16))).add (h₃.const_mul (4 * C))))
  simp only [mul_zero, add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with n hn hn₀
  have hd := Real.rpow_pos_of_pos hn₀ (3 / 5 : ℝ)
  rw [← one_mul (n ^ (3 / 5 : ℝ)), ← div_le_iff₀ hd]
  have hpow : Real.sqrt n / n ^ (3 / 5 : ℝ) = n ^ (-(1 / 10) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn₀]
    norm_num
  have hinv (a : ℝ) : (n ^ a)⁻¹ = n ^ (-a) := (Real.rpow_neg hn₀.le a).symm
  have he : (M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
      C * (Real.sqrt 16 * Real.sqrt n + 4)) / n ^ (3 / 5 : ℝ) =
      2 * M * (Real.log n / n ^ (1 / 10 : ℝ)) +
        (2 * M * Real.log 6 + C * Real.sqrt 16) * n ^ (-(1 / 10) : ℝ) +
          4 * C * n ^ (-(3 / 5) : ℝ) := by
    rw [show Real.log n / n ^ (1 / 10 : ℝ) = Real.log n * n ^ (-(1 / 10) : ℝ) by
      rw [div_eq_mul_inv, hinv], ← hpow, ← hinv (3 / 5 : ℝ)]
    simp only [div_eq_mul_inv]
    ring
  exact he.trans_le hn.le

private theorem powRate_local_threshold (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B) :
    ∀ᶠ s : ℝ in atTop, 2 ≤ s ∧
      B * (2 * Real.sqrt s) * Real.log (6 * s) +
        A * (2 * s ^ (5 / 8 : ℝ) + s ^ (1 / 4 : ℝ)) ≤ s ^ (3 / 4 : ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have h₃ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  have h₄ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have ht := (((h₁.const_mul (2 * B)).add (h₂.const_mul (2 * B * Real.log 6))).add
    (h₃.const_mul (2 * A))).add (h₄.const_mul A)
  simp only [mul_zero, add_zero] at ht
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hlim
  have hs₀ : 0 < s := by linarith
  refine ⟨hs, ?_⟩
  rw [← one_mul (s ^ (3 / 4 : ℝ)), ← div_le_iff₀ (Real.rpow_pos_of_pos hs₀ _)]
  have he (a : ℝ) : s ^ a / s ^ (3 / 4 : ℝ) = s ^ (a - 3 / 4) :=
    (Real.rpow_sub hs₀ a (3 / 4)).symm
  rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hs₀.ne', Real.sqrt_eq_rpow]
  have hh : (B * (2 * s ^ (1 / 2 : ℝ)) * (Real.log 6 + Real.log s) +
      A * (2 * s ^ (5 / 8 : ℝ) + s ^ (1 / 4 : ℝ))) / s ^ (3 / 4 : ℝ) =
      2 * B * (Real.log s / s ^ (1 / 4 : ℝ)) +
        2 * B * Real.log 6 * s ^ (-(1 / 4) : ℝ) +
        2 * A * s ^ (-(1 / 8) : ℝ) + A * s ^ (-(1 / 2) : ℝ) := by
    simp only [mul_add, add_div]
    rw [show B * (2 * s ^ (1 / 2 : ℝ)) * Real.log 6 =
          (2 * B * Real.log 6) * s ^ (1 / 2 : ℝ) by ring,
      show B * (2 * s ^ (1 / 2 : ℝ)) * Real.log s =
          (2 * B * Real.log s) * s ^ (1 / 2 : ℝ) by ring,
      show A * (2 * s ^ (5 / 8 : ℝ)) = (2 * A) * s ^ (5 / 8 : ℝ) by ring]
    simp only [mul_div_assoc, he]
    norm_num
    simp only [div_eq_mul_inv, ← Real.rpow_neg hs₀.le]
    ring
  simpa only [hh, one_mul] using hlim.le

private theorem powRate_shape_bad_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ᶠ s : ℝ in atTop, ∀ S : Finset (Vertex 1),
      P {ω | ¬powRateShape μ S s ω} ≤
        ENNReal.ofReal ((S.card : ℝ) ^ 2 * Real.exp (-(s ^ (1 / 4 : ℝ)))) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  filter_upwards [powRate_local_threshold A B hA hB] with s hs S
  let Bad (x y : Vertex 1) :=
    {ω : Config 1 | ‖point y - point x‖ ≤ 4 * s ∧ s ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
  have hs₀ : 0 < s := by linarith only [hs.1]
  have hs₁ : 1 ≤ s := by linarith only [hs.1]
  have hpair (x y : Vertex 1) : P (Bad x y) ≤ ENNReal.ofReal (Real.exp (-(s ^ (1 / 4 : ℝ)))) := by
    by_cases hxy : x = y
    · subst y
      have hbad : Bad x x = ∅ := by
        ext ω
        simp only [Bad, mem_ofPred_eq, sub_self, map_zero, passageTime_self,
          NNReal.coe_zero, abs_zero, mem_empty_iff_false]
        exact iff_false_intro fun h => (not_lt_of_ge (Real.rpow_nonneg hs₀.le _)) h.2
      simp [hbad]
    let d := ‖point y - point x‖
    let V := s ^ (1 / 4 : ℝ)
    have hV : 1 ≤ V := Real.one_le_rpow hs₁ (by norm_num)
    have hcon := hconc P hP x y hxy V hV
    obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ x y hxy
    refine (measure_mono ?_).trans hcon
    intro ω hω
    change d ≤ 4 * s ∧ _ at hω
    change A * (Real.sqrt (d * V) + V) < _
    have h4 : Real.sqrt (4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
      (by norm_num)).mpr (by norm_num)
    have hsqrt : Real.sqrt d ≤ 2 * Real.sqrt s := by
      refine (Real.sqrt_le_sqrt hω.1).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    have hsqrt' : Real.sqrt (d * V) ≤ 2 * s ^ (5 / 8 : ℝ) := by
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hω.1 (by positivity))).trans_eq ?_
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [h4, Real.sqrt_eq_rpow, show s * V = s ^ (5 / 4 : ℝ) by
        dsimp only [V]; nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs₀]; norm_num,
        ← Real.rpow_mul hs₀.le]
      norm_num
    have hlog : Real.log (2 + d) ≤ Real.log (6 * s) :=
      Real.log_le_log (by dsimp [d]; positivity) (by linarith only [hω.1, hs₁])
    have hmean' : |(∫ ξ, (passageTime ξ x y : ℝ) ∂P) - μ.val (point y - point x)| ≤
        B * (2 * Real.sqrt s) * Real.log (6 * s) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hB.le) hlog
        (Real.log_nonneg (by dsimp [d]; linarith only [norm_nonneg (point y - point x)] : 1 ≤
          2 + d)) (by positivity)
      linarith only [hh, hhi]
    have htri := abs_sub_le (passageTime ω x y : ℝ)
      (∫ ξ, (passageTime ξ x y : ℝ) ∂P) (μ.val (point y - point x))
    have ht := mul_le_mul_of_nonneg_left (add_le_add_right hsqrt' V) hA.le
    exact lt_of_not_ge (fun hh => (not_lt_of_ge (by
      linarith only [htri, hmean', ht, hs.2, hh] : _ ≤ s ^ (3 / 4 : ℝ))) hω.2)
  have hsub : {ω | ¬powRateShape μ S s ω} ⊆ ⋃ xy ∈ S ×ˢ S, Bad xy.1 xy.2 := by
    intro ω hω
    change ¬powRateShape μ S s ω at hω
    simp only [powRateShape, not_forall, not_le, exists_prop] at hω
    obtain ⟨x, hx, y, hy, hxy, herr⟩ := hω
    exact mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy, herr⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _xy ∈ S ×ˢ S, ENNReal.ofReal (Real.exp (-(s ^ (1 / 4 : ℝ)))) :=
      Finset.sum_le_sum fun xy _ => hpair xy.1 xy.2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        positivity)]
      simp [Finset.card_product, pow_two]

private theorem powRate_box_shape_eventual (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop,
      ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ^ 2 *
        Real.exp (-(s ^ (1 / 4 : ℝ))) ≤ 1 / 4 := by
  let D := (2 * C + 3) ^ (4 : ℕ)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 80 1 zero_lt_one).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).const_mul D
  simp only [Function.comp_apply, neg_mul, one_mul, mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with s hs hlim
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hcard : ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ≤
      (2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast stripCompare_card_box_le 0 ⌈C * s ^ (5 : ℕ)⌉₊
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ C * s ^ (5 : ℕ) by positivity)).le
  have hpow : 1 ≤ s ^ (5 : ℕ) := one_le_pow₀ hs
  have hside : 2 * (⌈C * s ^ (5 : ℕ)⌉₊ : ℕ) + 1 ≤ (2 * C + 3) * s ^ (5 : ℕ) := by
    linarith only [hceil, hpow, show (2 * C + 3) * s ^ (5 : ℕ) =
      2 * (C * s ^ (5 : ℕ)) + 3 * s ^ (5 : ℕ) by ring]
  have he : (s ^ (1 / 4 : ℝ)) ^ (80 : ℝ) = s ^ (20 : ℕ) := by
    rw [← Real.rpow_mul hs₀, ← Real.rpow_natCast]
    norm_num
  have hcard' : ((stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊).card : ℝ) ^ 2 ≤ D * s ^ (20 : ℕ) := by
    refine (pow_le_pow_left₀ (by positivity) (hcard.trans
      (pow_le_pow_left₀ (by positivity) hside 2)) 2).trans_eq ?_
    dsimp only [D]
    ring
  exact (mul_le_mul_of_nonneg_right hcard' (Real.exp_nonneg _)).trans (by
    rw [he] at hlim
    simpa only [mul_assoc] using hlim.le)

theorem powRate_exists_initial_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (θ C : ℝ), minWeight F < v ∧ 0 < θ ∧ 0 < C ∧
      ∀ᶠ s : ℝ in atTop, ∀ w : Vertex 1,
        s ^ (5 : ℕ) / 4 ≤ ‖point w‖ → ‖point w‖ ≤ 4 * s ^ (5 : ℕ) →
        (2 : ℝ≥0∞)⁻¹ ≤
          P (powRateGeodesics μ (stripCompareBox 0 ⌈C * s ^ (5 : ℕ)⌉₊) s w v
            (C * s ^ (5 : ℕ)) (θ * s ^ (5 : ℕ))
            (μ.val (point w) + (s ^ (5 : ℕ)) ^ (3 / 5 : ℝ))) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨v, hv, _, θ, c, K, hθ, hc, hK, hsc⟩ :=
    exists_strictComparison_of_atom_lt_half F hexp hatom
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  have htail : Tendsto (fun n : ℝ => K * Real.exp (-(c * (n / 4)))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℝ => -(c * (n / 4))) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const (show 0 < c / 4 by positivity)) using 1
      ext n
      simp only [id_eq, Function.comp_apply]
      ring
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hh).const_mul K
  have ht := htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  have hp : Tendsto (fun s : ℝ => s ^ (5 : ℕ)) atTop atTop := tendsto_pow_atTop (show (5 : ℕ) ≠
    0 by decide)
  refine ⟨v, θ / 4, 4 * K, hv, by positivity, by positivity, ?_⟩
  filter_upwards [hp.eventually ht, hp.eventually (powRate_eventual_cost M C),
    hp.eventually_ge_atTop (1 : ℝ), powRate_shape_bad_le F hW P hP μ hμ,
    powRate_box_shape_eventual (4 * K) (by positivity)] with s htail herr hn₁ hshape hbox
  intro w hw₁ hw₂
  let n : ℝ := s ^ (5 : ℕ)
  have hn₀ : 0 < n := by linarith
  have hw : w ≠ 0 := by
    rintro rfl
    simp [point_zero] at hw₁
    linarith
  have hB := (hsc P hP).2.2 w hw
  let E := ∫ ω, (passageTime ω 0 w : ℝ) ∂P
  let τ := μ.val (point w) + n ^ (3 / 5 : ℝ)
  let A := {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧
      walkCost ω γ = passageTime ω 0 w ∧
      (K * ‖point w‖ < γ.length ∨ (heavyCount v ω γ : ℝ) < θ * ‖point w‖)}
  let B := {ω | τ < (passageTime ω 0 w : ℝ)}
  have hA : P A ≤ ENNReal.ofReal (1 / 8) := by
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ htail.le
    gcongr
  have hmean' := (hmean P hP μ hμ 0 w hw.symm).2
  rw [point_zero, sub_zero] at hmean'
  have hsqrt : Real.sqrt ‖point w‖ ≤ 2 * Real.sqrt n := by
    convert Real.sqrt_le_sqrt hw₂ using 1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num)] <;> norm_num]
  have hlog : Real.log (2 + ‖point w‖) ≤ Real.log 6 + Real.log n := by
    rw [← Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hn₀.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hmul := mul_le_mul hsqrt hlog (Real.log_nonneg (by linarith only [norm_nonneg (point w)]))
    (by positivity)
  have hsqrt' : Real.sqrt (‖point w‖ * 4) ≤ Real.sqrt 16 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.sqrt_le_sqrt (by linarith)
  have he : E + C * (Real.sqrt (‖point w‖ * 4) + 4) ≤ τ := by
    have h₁ := mul_le_mul_of_nonneg_left hmul hM.le
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right hsqrt' 4) hC.le
    dsimp only [E, τ]
    linarith only [hmean', h₁, h₂, herr]
  have hC' := hconc P hP 0 w hw.symm 4 (by norm_num)
  rw [point_zero, sub_zero] at hC'
  have hB' : P B ≤ ENNReal.ofReal (1 / 8) := by
    refine ((measure_mono ?_).trans hC').trans (ENNReal.ofReal_le_ofReal ?_)
    · intro ω hω
      change τ < (passageTime ω 0 w : ℝ) at hω
      exact (by linarith only [he, hω] :
        C * (Real.sqrt (‖point w‖ * 4) + 4) < (passageTime ω 0 w : ℝ) - E).trans_le
          (le_abs_self _)
    · rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hae := ae_exists_isPath_walkCost_eq_passageTime (by norm_num : 1 ≤ (1 : ℕ)) F hW.2 P hP
  let S := stripCompareBox 0 ⌈4 * K * n⌉₊
  let D := {ω | ¬powRateShape μ S s ω}
  let G := powRateGeodesics μ S s w v (4 * K * n) (θ / 4 * n) τ
  have hD : P D ≤ ENNReal.ofReal (1 / 4) :=
    (hshape S).trans (ENNReal.ofReal_le_ofReal hbox)
  change (2 : ℝ≥0∞)⁻¹ ≤ P G
  apply corSavings_measure_half_of_compl (powRateGeodesics_measurable ..)
  have hsub : Gᶜ ≤ᵐ[P] (A ∪ B) ∪ D := by
    filter_upwards [hae] with ω hω hbad
    by_contra h
    have hAω : ω ∉ A := fun h' => h (Or.inl (Or.inl h'))
    have hBω : ω ∉ B := fun h' => h (Or.inl (Or.inr h'))
    have hDω : powRateShape μ S s ω := not_not.mp fun h' => h (Or.inr h')
    obtain ⟨p, hp, hcost⟩ := hω 0 w
    have hp' : ¬ (K * ‖point w‖ < p.length ∨
        (heavyCount v ω p : ℝ) < θ * ‖point w‖) := fun h' => hAω ⟨p, hp, hcost, h'⟩
    push Not at hp'
    apply hbad
    refine ⟨hDω, p, hp, hcost, hp'.1.trans ?_, le_trans ?_ hp'.2, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hw₂ hK.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hw₁ hθ.le]
    · rw [hcost]
      exact le_of_not_gt hBω
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hA hB')) hD).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8 + 1 / 8) (by norm_num),
    show (1 / 8 : ℝ) + 1 / 8 + 1 / 4 = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end FPPLattice
