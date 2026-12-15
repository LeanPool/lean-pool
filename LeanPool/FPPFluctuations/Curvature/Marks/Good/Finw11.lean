/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Finw11
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Center.UniformFin
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Good
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Window
import LeanPool.FPPFluctuations.Curvature.Marks.Long.Finw11
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Finw11
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Good marks and confinement in the window. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

open Classical in
/-- **X7 = m:good with m:close** (pl:4383–4400), "up to mass" (m:measure) written out with a
measurable good set per site: at each `o ∈ 𝒪`, on `G o`, (1) `o` is an encounter (G1b, `P_* = (log
n)^{A₀}`, `R_* = 2n^{1 − h₀/8 + h₀/32}`) and at least a fraction `1 − ω₀` of the radii of `𝒟`
  (m:radii,
`radiiExps` with `λ₁ = h₀/8`, `λ₂ = h₀/4`) pass both tests of (o:walks) (G1b `RadiusPasses`, adapter
instantiation) at slack `σ Q_r`; (2) (m:close) every short option at `o` (both classes, every
admissible kind) has its site at cut `i` within `n^{−h₀/2} W_r` of `o` for every `r ∈ 𝒟`, before
and after the displacement. -/
theorem marks_good (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ (T₀ : ℕ) (D₀ τ ω₀ : ℝ), 4 ≤ T₀ → 1 ≤ D₀ → 0 < τ → τ < 1 / 4 → 0 < ω₀ →
    ∃ σ c₅ C : ℝ, 0 < σ ∧ 0 < c₅ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Site → Set RSample, (∀ o, MeasurableSet (G o)) ∧
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ω ∈ G o,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
          (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) ∧
        (1 - ω₀) * ((radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)).card : ℝ) ≤
          (((radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)).filter fun j =>
            RadiusPasses μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr) σ
            D₀ τ T₀
              (2 ^ j) (siteVertex (k ^ 19) (respShift μ k t) o) (primaryField ω)).card : ℝ) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
              ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∫⁻ ω in (G o)ᶜ,
          ENNReal.ofReal (siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k
          ^ 20) (k ^ 19)) ω o) ∂sampleLaw F ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₅)) := by
  exact marks_good_of_inputs
    (h_long_tight := @long_tight)
    (h_siteLambda_sum_moment_le := @siteLambda_sum_moment_le)
    (h_siteLambda_pos_mem_encounterSet := @siteLambda_pos_mem_encounterSet)
    (h_optionWalk_repair := @optionWalk_repair)
    (h_marks_units := @marks_units)
    (h_encounter_many_fail_le_of_useful := @encounter_many_fail_le_of_useful)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_respTilt_slope_scales_of_useful := @respTilt_slope_scales_of_useful)
    (h_scaleR_growth := @scaleR_growth)
    F hU P hP μ hμ

/-- **X8 = m:window** (pl:4402–4413): at an encounter satisfying m:close and the shell bound,
the ordinary short walks and the outer pieces of short options obey the window bound. The
middle piece has an additional allowance for motion in the replaced layer. The estimate holds
for every encounter exponent `A₀ ≥ 1`. -/
theorem marks_window (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∃ B' : ℝ, 0 < B' ∧ ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ Z : ℝ, 0 ≤ Z → ∃ CZ : ℝ, 0 < CZ ∧ ∀ η : ℝ, 0 < η →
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
        ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
          (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) →
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
            IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift (respShift μ k t) κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) :
              ℝ)| ≤
                  ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t) →
        ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4),
        shellZ μ t ((((o.2 * ((respShift μ k t) : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℤ) * (k ^ 19))) (k ^
        19)
            (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam (o.1 : ℤ)
            ((2 : ℝ) ^ j * (k ^ 19)) (primaryField ω) ≤ ENNReal.ofReal Z →
        4 * (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ≤ η * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t ∧
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) ∧
        3 * ((2 : ℝ) ^ j * (k ^ 19)) * ((k : ℝ) ^ 20) ^ (h₀ / 32) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) :
        ℝ) ∧
        ∀ h : ℝ, 0 < h → h ≤ 1 / 16 →
        (∀ (J : Cls) (W : FullWalk (k ^ 19) pr.m) (v M : ℝ),
          fullValue μ t (k ^ 19) pr J (primaryField ω) W = (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) → v ≤ M + 4 * (lagWindow μ t B₀
          (k ^ 20) (k ^ 19)) →
          ∀ z ∈ W.walk.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
              ^ (1 / 20 : ℝ)) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
          ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m o.1 κ,
          IsShortOption μ t (k ^ 19) (respShift μ k t) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) J
          (primaryField ω) (auxField ω) W →
          (∀ z ∈ W.pre.support ++ W.post.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
              ^ (1 / 20 : ℝ)) ∧
          ∀ z ∈ W.mid.support,
            |scaledU (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤ h →
            |scaledY μ t (siteVertex (k ^ 19) (respShift μ k t) o) ((2 : ℝ) ^ j * (k ^ 19)) z| ≤
              ((k : ℝ) ^ 20) ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * (k ^ 19)))
              ^ (1 / 20 : ℝ) +
                Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ ((2 : ℝ) ^ j *
                (k ^ 19)) t) := by
  exact marks_window_of_inputs
    (h_center_holdsWOP_uniform := @center_holdsWOP_uniform)
    (h_optionWalk_repair := @optionWalk_repair)
    (h_scaleR_growth := @scaleR_growth)
    F hU P hP μ hμ

end FPPCurvature
