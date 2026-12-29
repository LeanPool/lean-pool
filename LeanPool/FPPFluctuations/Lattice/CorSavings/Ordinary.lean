/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorSavings.Cover
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.CorSavings.Trials
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs

/-! Classical estimates give the initial event of a cheap short path with many heavy edges. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corSavings_eventually_error (M C : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      M * (2 * Real.sqrt n) * (Real.log 6 + Real.log n) +
        C * (Real.sqrt 8 * Real.sqrt n + 2) ≤ n ^ (3 / 5 : ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have h₃ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)
  have hh := ((((h₁.const_mul (2 * M)).add
    (h₂.const_mul (2 * M * Real.log 6 + C * Real.sqrt 8))).add (h₃.const_mul (2 * C))))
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
      C * (Real.sqrt 8 * Real.sqrt n + 2)) / n ^ (3 / 5 : ℝ) =
      2 * M * (Real.log n / n ^ (1 / 10 : ℝ)) +
        (2 * M * Real.log 6 + C * Real.sqrt 8) * n ^ (-(1 / 10) : ℝ) +
          2 * C * n ^ (-(3 / 5) : ℝ) := by
    rw [show Real.log n / n ^ (1 / 10 : ℝ) = Real.log n * n ^ (-(1 / 10) : ℝ) by
      rw [div_eq_mul_inv, hinv], ← hpow, ← hinv (3 / 5 : ℝ)]
    simp only [div_eq_mul_inv]
    ring
  exact he.trans_le hn.le

theorem corSavings_exists_ordinary_paths
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (θ C N : ℝ), minWeight F < v ∧ 0 < θ ∧ 0 < C ∧ 1 ≤ N ∧
      ∀ n : ℝ, N ≤ n → ∀ w : Vertex 1, n / 4 ≤ ‖point w‖ → ‖point w‖ ≤ 4 * n →
        (2 : ℝ≥0∞)⁻¹ ≤
          P (corSavingsPaths w v (C * n) (θ * n) (μ.val (point w) + n ^ (3 / 5 : ℝ)) univ) := by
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
  have ht := htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (corSavings_eventually_error M C))
  refine ⟨v, θ / 4, 4 * K, max 1 N, hv, by positivity, by positivity, le_max_left _ _,
    fun n hn w hw₁ hw₂ => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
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
  have hA : P A ≤ ENNReal.ofReal (1 / 4) := by
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (hN n ((le_max_right _ _).trans hn)).1.le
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
  have hsqrt' : Real.sqrt (‖point w‖ * 2) ≤ Real.sqrt 8 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith)
  have he : E + C * (Real.sqrt (‖point w‖ * 2) + 2) ≤ τ := by
    have h₁ := mul_le_mul_of_nonneg_left hmul hM.le
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add_right hsqrt' 2) hC.le
    dsimp only [E, τ]
    linarith only [hmean', h₁, h₂, (hN n ((le_max_right _ _).trans hn)).2]
  have hC' := hconc P hP 0 w hw.symm 2 (by norm_num)
  rw [point_zero, sub_zero] at hC'
  have hB' : P B ≤ ENNReal.ofReal (1 / 4) := by
    refine ((measure_mono ?_).trans hC').trans (ENNReal.ofReal_le_ofReal ?_)
    · intro ω hω
      change τ < (passageTime ω 0 w : ℝ) at hω
      exact (by linarith only [he, hω] :
        C * (Real.sqrt (‖point w‖ * 2) + 2) < (passageTime ω 0 w : ℝ) - E).trans_le
          (le_abs_self _)
    · rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hae := ae_exists_isPath_walkCost_eq_passageTime (by norm_num : 1 ≤ (1 : ℕ)) F hW.2 P hP
  let G := corSavingsPaths w v (4 * K * n) (θ / 4 * n) τ univ
  apply corSavings_measure_half_of_compl (corSavingsPaths_measurable ..)
  have hsub : Gᶜ ≤ᵐ[P] A ∪ B := by
    filter_upwards [hae] with ω hω hbad
    by_contra h
    have hAω : ω ∉ A := fun h' => h (Or.inl h')
    have hBω : ω ∉ B := fun h' => h (Or.inr h')
    obtain ⟨p, hp, hcost⟩ := hω 0 w
    have hp' : ¬ (K * ‖point w‖ < p.length ∨
        (heavyCount v ω p : ℝ) < θ * ‖point w‖) := fun h' => hAω ⟨p, hp, hcost, h'⟩
    push Not at hp'
    apply hbad
    refine ⟨p, hp, hp'.1.trans ?_, le_trans ?_ hp'.2, ?_, fun _ _ => mem_univ _⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hw₂ hK.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hw₁ hθ.le]
    · rw [hcost]
      exact le_of_not_gt hBω
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hA hB').trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) + 1 / 4 = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

end FPPLattice
