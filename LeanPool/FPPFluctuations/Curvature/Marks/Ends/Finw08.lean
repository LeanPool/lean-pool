/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Pairs
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Gap
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful

/-! Unconditional exports for CM-ENDS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **m:delta** (pl:4328–4329): w.o.p. `|Δ| ≤ P_* n^{a/2} Q`, `a = h₀/20000`. -/
theorem levelGap_le_holdsWOP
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
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t
            := by
  exact @levelGap_le_holdsWOP_of_inputs
    @ae_levelMin_eq
    @layeredProfile_sub_linearExit_of_useful
    @respTilt_slope_scales_of_useful
    @profile_holder_of_useful
    @scaleR_growth
    @layeredProfile_finite_groupValue_eq_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

/-- **m:ends, early layers** (pl:4336–4341): w.o.p. no site with `iL < n^{1 − h₀/16}` (and
`|jd| ≤ n³/2`) has positive mass, for every `B₀ > 0`. -/
theorem siteLambda_early_eq_zero
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
          ω o = 0 := by
  exact @siteLambda_early_eq_zero_of_inputs
    @ae_levelMin_eq
    @ae_existsUnique_isLexOptimal
    @respTilt_slope_scales_of_useful
    @scaleR_growth
    @whole_holdsWOP
    @strict_labels
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' B₀ hB₀

/-- **m:ends witnesses** (pl:4333–4335): there is `A₀` (after `B₀`) such that w.o.p. every site with
positive mass, `|jd| ≤ n³/2` and at time distance at least `R_* = 2n^{1 − λ₁ + υ}` from both ends
  is an
encounter of G1b (`encounterSet`, `P_* = (log n)^{A₀}`), for every `λ₁, υ` of o:scale. -/
theorem siteLambda_pos_mem_encounterSet
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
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
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
          19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω) := by
  exact @siteLambda_pos_mem_encounterSet_of_inputs
    @ae_levelMin_eq
    @ae_existsUnique_isLexOptimal
    @respTilt_slope_scales_of_useful
    @scaleR_growth
    @whole_holdsWOP
    @strict_labels
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' B₀ hB₀

end FPPCurvature
