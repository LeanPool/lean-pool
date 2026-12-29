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
public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowShrink.Chart
import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The inverse logarithmic direction estimate from the variable-delay width bound. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

private theorem pow_shrink_log_rate {C c σ b K : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hσ : 0 < σ) (hb : 0 < b) (_hK : 0 < K) :
    ∀ᶠ s : ℝ in atTop,
      2 * C * Real.exp (-Real.exp (c * (Real.log (b * Real.log s)) ^ σ)) ≤
        (Real.log s) ^ (-K) := by
  let l := fun s : ℝ => b * Real.log s
  have hl := Real.tendsto_log_atTop.const_mul_atTop hb
  have hlog := Real.tendsto_log_atTop.comp hl
  have hlim := (tendsto_exp_mul_div_rpow_atTop (1 / σ) c hc).comp
    ((tendsto_rpow_atTop hσ).comp hlog)
  filter_upwards [hlim.eventually_ge_atTop (K + 1),
    hlog.eventually_ge_atTop (max 1 (Real.log (2 * C) - K * Real.log b)),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with s hrate hlog' hs
  have hlog₀ : 0 < Real.log (l s) := zero_lt_one.trans_le ((le_max_left ..).trans hlog')
  change K + 1 ≤ Real.exp (c * (Real.log (l s)) ^ σ) /
    ((Real.log (l s)) ^ σ) ^ (1 / σ : ℝ) at hrate
  rw [← Real.rpow_mul hlog₀.le, mul_one_div, div_self hσ.ne', Real.rpow_one] at hrate
  have hrate' := (le_div_iff₀ hlog₀).mp hrate
  have hlogeq : Real.log (l s) = Real.log b + Real.log (Real.log s) :=
    Real.log_mul hb.ne' hs.ne'
  rw [← Real.exp_log (show 0 < 2 * C by positivity), ← Real.exp_add, Real.rpow_def_of_pos hs]
  apply Real.exp_le_exp.mpr
  have hlast := (le_max_right (1 : ℝ) (Real.log (2 * C) - K * Real.log b)).trans hlog'
  change Real.log (2 * C) - K * Real.log b ≤ Real.log (l s) at hlast
  linear_combination hlast + hrate' - K * hlogeq

private theorem pow_shrink_support_threshold (B : ℝ) {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧
      B * (s ^ (-γ)) ^ (1 / 5 : ℝ) ≤ Real.exp (-(γ / 6 * Real.log s)) ∧
      Real.exp (-(γ / 6 * Real.log s)) ≤ θ := by
  have ha : 0 < γ / 30 := by positivity
  have hb : 0 < γ / 6 := by positivity
  have hθ' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Real.tendsto_log_atTop.const_mul_atTop hb)).eventually (gt_mem_nhds hθ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop B, hθ'] with s hs hB' hθ'
  refine ⟨hs, ?_, hθ'.le⟩
  rw [← Real.rpow_mul hs.le, show -γ * (1 / 5) = -(γ / 5) by ring,
    show -(γ / 6 * Real.log s) = Real.log s * (-(γ / 6)) by ring, ← Real.rpow_def_of_pos hs,
    show -(γ / 6) = γ / 30 + -(γ / 5) by ring, Real.rpow_add hs]
  exact mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hs.le _)

/-- power.tex, lines 660–666. Small support gaps force inverse-logarithmic directional proximity. -/
theorem pow_direction_le_log_of_width_of_inputs
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hwidth : ∃ C c σ : ℝ, 0 < C ∧ 0 < c ∧ 0 < σ ∧
      ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1,
        powWidth μ t l ≤ C * Real.exp (-Real.exp (c * (Real.log l) ^ σ))) :
    ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    convert h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num)
      (by norm_num) using 1
    norm_num
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨θ, hθ, hchart⟩ := pow_shrink_circle_le_width μ hS hC1
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
  obtain ⟨B, hB, hgap⟩ := exists_norm_fderiv_sub_le_rpow μ (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hC1
  norm_num at hgap
  obtain ⟨C, c, σ, hC, hc, hσ, hw⟩ := hwidth
  intro γ K hγ hK
  have hb : 0 < γ / 6 := by positivity
  filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop hb).eventually hw,
    pow_shrink_log_rate hC hc hσ hb hK, pow_shrink_support_threshold B hγ hθ] with s hwidth hrate
      hs e e' he he' h
  obtain ⟨_, hth, hθ'⟩ := hs
  have he₀' : e' ≠ 0 := by intro hh; rw [hh, norm_zero] at he'; norm_num at he'
  have hg₀ := sub_nonneg.mpr (fderiv_apply_le_norm μ he₀' (hC1.1 e' he₀') e)
  have hsmall := (hgap e e' he he').trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg₀ h (by norm_num)) hB.le).trans hth)
  obtain ⟨t, ht⟩ := hchart e e' he he' (γ / 6 * Real.log s) (hsmall.trans hθ') hsmall
  exact ht.trans ((mul_le_mul_of_nonneg_left (hwidth t) (by norm_num)).trans
    (by simpa only [mul_assoc] using hrate))

end FPPLattice
