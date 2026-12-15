/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Contact.Init.Secants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The initial rate flatness bound in the planar campaign. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `r:initial` (pl:513–516): `R_{1/20}`. -/
theorem rateFlat_initial_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    RateFlat P μ (1 / 20) := by
  obtain ⟨d₀, hd₀, hsecants⟩ := corRate_small_secants_of_useful F hU P hP μ hμ
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hslope : Tendsto (fun s : ℕ => Real.log (s : ℝ) ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hlog
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and (hslope.eventually (gt_mem_nhds hd₀)))
  refine ⟨max S 3, ?_⟩
  intro s hs k hk z x y hx hxy hy
  obtain ⟨hlog₁, hd_lt⟩ := hS s ((le_max_left _ _).trans hs)
  have hs_pos : 0 < (s : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) ((le_max_right S 3).trans hs)
  let d := Real.log (s : ℝ) ^ (-(1 / 20 : ℝ))
  have hd : d ∈ Ioo 0 d₀ :=
    ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog₁) _, hd_lt⟩
  have hpow : d ^ (-(12 : ℝ)) = Real.log (s : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp only [d]
    rw [← Real.rpow_mul (zero_le_one.trans hlog₁)]
    norm_num
  have hwindow : 1 / (s : ℝ) ≤ Real.exp (-(d ^ (-(12 : ℝ)))) := by
    calc
      1 / (s : ℝ) = Real.exp (-Real.log (s : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hs_pos, one_div]
      _ ≤ Real.exp (-(d ^ (-(12 : ℝ)))) := by
        rw [hpow, Real.exp_le_exp, neg_le_neg_iff]
        exact Real.rpow_le_self_of_one_le hlog₁ (by norm_num)
  exact (hsecants d hd k hk z x y hx hxy (hy.trans hwindow)).2.2

end FPPCurvature
