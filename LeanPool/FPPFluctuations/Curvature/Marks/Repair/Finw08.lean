/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Optional
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Minimum
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Uniform
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.RepairWalk
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Continuation

/-! Unconditional exports for CM-REPAIR. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **X6 = m:optional, first clause** (pl:4249–4251): w.o.p., every option minimum (Definition
i:options at any layer, cutoffs `|z| ≤ n³` or `±∞`, G1a's `OptionKind.IsExtAdmissible`) for one
  class
is finite and within `P_* Q_L` of the finite `M_J`. -/
theorem optionMin_near_levelMin
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
          ∃ v M : ℝ,
            (⨅ (y : ℤ) (w : ℤ), optionMin μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω)
            (auxField ω) i κ y w) =
              (v : EReal) ∧
            levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) ∧
            |v - M| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t := by
  exact @optionMin_near_levelMin_of_inputs
    @whole_holdsWOP
    @continuation_eq_iInf_layeredWalk
    @respTilt_slope_scales_of_useful
    @scaleU_le_rpow_of_useful
    @scaleR_growth
    @intervalZ_tail_and_freq
    @intervalTests_of_intervalZ_le
    @kernelPrice_eq_tangentLine
    @profileE_profileK_bounds_of_useful
    @ae_levelMin_eq
    @ae_existsUnique_isLexOptimal
    @optionMin_eq_iInf_optionValue
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

/-- **m:uniform** (pl:4253): w.o.p., at every lag `b` and every layer, `V_i^±(b)` and `V(b)` are
finite and `|V_i^±(b) − V(b)| ≤ P_* Q_L`. -/
theorem lagValues_near_lagMin
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ, ∃ vp vm v : ℝ,
          vPlus μ t (k ^ 19) (respShift μ k t) pr ω i b = (vp : EReal) ∧
          vMinus μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b = (vm : EReal) ∧
          lagMin μ t (k ^ 19) pr (primaryField ω) b = (v : EReal) ∧
          |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤ Real.log
          ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t := by
  exact @lagValues_near_lagMin_of_inputs
    @whole_holdsWOP
    @continuation_eq_iInf_layeredWalk
    @respTilt_slope_scales_of_useful
    @scaleU_le_rpow_of_useful
    @scaleR_growth
    @intervalZ_tail_and_freq
    @intervalTests_of_intervalZ_le
    @kernelPrice_eq_tangentLine
    @profileE_profileK_bounds_of_useful
    @ae_levelMin_eq
    @ae_existsUnique_isLexOptimal
    @optionMin_eq_iInf_optionValue
    @marks_units
    @arrival_eq_iInf_layeredWalk
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

/-- **m:optional, repair clause** (pl:4251–4252): for fixed `B₁`, w.o.p. every option walk of value
at
most `M_J + (log n)^{B₁} Q_L` has all its vertices at heights in `[−n², n²]`, transverse motion at
most `P_* W_L` in the layer `i` (from its entry site), and the ordinary walk obtained by replacing
layer `i` (from the height `y₁` before any displacement at cut `i` to the height after any
displacement at cut `i + 1`) has value at most `M_J + P_* Q_L`. -/
theorem optionWalk_repair
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (hB₁ : 0 < B₁) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v :
          EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t) κ.dispCut))|
            ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) := by
  exact @optionWalk_repair_of_inputs
    @whole_holdsWOP
    @continuation_eq_iInf_layeredWalk
    @respTilt_slope_scales_of_useful
    @scaleU_le_rpow_of_useful
    @scaleR_growth
    @intervalZ_tail_and_freq
    @intervalTests_of_intervalZ_le
    @kernelPrice_eq_tangentLine
    @profileE_profileK_bounds_of_useful
    @ae_levelMin_eq
    @ae_existsUnique_isLexOptimal
    @optionMin_eq_iInf_optionValue
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' B₁ hB₁

/-- **m:continuation** (pl:4258–4260): w.o.p., `|H_{i+1}(w) − H_{i+1}(w + d)| ≤ P_* Q_L` for
`|w| ≤ 2n²`, both values finite. -/
theorem continuation_shift_near
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ,
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) = (c :
          EReal) ∧
          |a - c| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t := by
  exact @continuation_shift_near_of_inputs
    @whole_holdsWOP
    @intervalZ_tail_and_freq
    @intervalTests_of_intervalZ_le
    @ae_levelMin_eq
    @continuation_eq_iInf_layeredWalk
    @kernelPrice_eq_tangentLine
    @profileE_profileK_bounds_of_useful
    @respTilt_slope_scales_of_useful
    @scaleU_le_rpow_of_useful
    @scaleR_growth
    @marks_units
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
