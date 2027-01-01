/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.ShellTest
import LeanPool.FPPFluctuations.Curvature.Exchange.Protect.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.CenterJoint
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.OptionEnds
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.ScaleMass
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Annulus
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Window
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Typical
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Mass
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Goal.Finw09
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes

/-! The mass estimate for the complement of the typical set (pl:5036–5047). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- The uniform good-marks estimate used to control the mass of atypical samples. -/
abbrev TypicalGoodMarksInput : Prop :=
  ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
          ENNReal.ofReal (siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
            (k ^ 20) (k ^ 19)) ω o) ∂sampleLaw F ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-c₅))

open Classical in
/-- The window estimates for the two coupled samples in the typical-set bound. -/
abbrev TypicalWindowInput : Prop :=
  ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
                  (k ^ 19)) t)

open Classical in
/-- The integrability and first moment bound for site masses of useful weights. -/
abbrev TypicalFirstMomentInput : Prop :=
  ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
        |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε

open Classical in
/-- The conclusion of `typical_mass_of_useful_of_inputs`. -/
private abbrev TypicalMassOfUsefulOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1) : Prop :=
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
    ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
    ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
    ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ cU C : ℝ, 0 < cU ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z
        Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-cU))

open Classical in
/-- The proof of `typical_mass_of_useful_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem typical_mass_of_useful_of_inputs_core (h_marks_good : TypicalGoodMarksInput)
    (h_marks_window : TypicalWindowInput) (h_mass_bound_of_useful : TypicalFirstMomentInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    TypicalMassOfUsefulOfInputsConclusion F μ := by
  unfold TypicalMassOfUsefulOfInputsConclusion
  obtain ⟨c₁, uStar, hc₁, huStar, huStar', hInterval⟩ := intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨εW, hεW, hWindow⟩ := h_marks_window F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  obtain ⟨εC, hεC, hCenter⟩ := typA_center_simultaneous F hU P hP μ hμ c₁ uStar hc₁ huStar huStar'
  let ε₀ := min 1 (min εW εC)
  refine ⟨c₁, uStar, hc₁, huStar, huStar', ε₀, lt_min zero_lt_one (lt_min hεW hεC), min_le_left ..,
  ?_⟩
  intro ε hε hε₀
  have hε1 : ε < 1 := hε₀.trans_le (min_le_left ..)
  obtain ⟨Cε₀, hCε₀, hInterval⟩ := hInterval ε hε hε1
  refine ⟨Cε₀, hCε₀, ?_⟩
  intro Cε hCε
  have hCεpos := hCε₀.trans_le hCε
  obtain ⟨lamW, hlamW, hWindow⟩ := hWindow ε hε (hε₀.trans_le ((min_le_right ..).trans (min_le_left
  ..))) Cε hCεpos
  obtain ⟨lamC, hlamC, hCenter⟩ := hCenter ε hε (hε₀.trans_le ((min_le_right ..).trans (min_le_right
  ..))) Cε hCεpos
  let lam₀ := min lamW lamC
  refine ⟨lam₀, lt_min hlamW hlamC, ?_⟩
  intro lam hlam hlam₀
  obtain ⟨hW, hhW, hhW', hWindow⟩ := hWindow lam hlam (hlam₀.trans (min_le_left ..))
  obtain ⟨hG, hhG, _, hGood⟩ := h_marks_good F hU P hP μ hμ
  obtain ⟨hM, hhM, hMass⟩ := h_mass_bound_of_useful F hU P hP μ hμ
  let h₁ := min hW (min hG hM)
  refine ⟨h₁, lt_min hhW (lt_min hhG hhM), (min_le_left ..).trans hhW', ?_⟩
  intro h₀ hh₀ hh₁
  have hh₀' := hh₁.trans_le ((min_le_left ..).trans hhW')
  obtain ⟨BW, hWindow⟩ := hWindow h₀ hh₀ (hh₁.trans_le (min_le_left ..))
  obtain ⟨BG, hGood⟩ := hGood h₀ hh₀ (hh₁.trans_le ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨BM, hMass⟩ := hMass h₀ hh₀ (hh₁.trans_le ((min_le_right ..).trans (min_le_right ..)))
  let B₀bar := max 1 (max BW (max BG BM))
  refine ⟨B₀bar, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro B₀ hB₀
  obtain ⟨A₀, hA₀, hGood⟩ := hGood B₀ ((le_max_left ..).trans ((le_max_right ..).trans
  ((le_max_right ..).trans hB₀)))
  obtain ⟨B', hB', hWindow⟩ := hWindow B₀ ((le_max_left ..).trans ((le_max_right ..).trans hB₀))
  have hMass := hMass B₀ ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans
  hB₀)))
  obtain ⟨Cz, cz, κz, hCz, hcz, hκz, kz, hTail⟩ := (hInterval Cε hCε).1
  have htail : ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4
  →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ)) :=
    ⟨Cz, cz, κz, hCz, hcz, hκz, kz, fun k hk t ht a b hab hlen u => (hTail k hk t ht a b hab hlen
    u).2.2⟩
  obtain ⟨Z, hZ, hShell⟩ := shellTest_freq_of_tail F hU P hP μ hμ h₀ hh₀ hh₀'
    c₁ uStar ε Cε hc₁ huStar huStar' hε hε1 hCεpos htail lam hlam (1 / 200) 100 (by norm_num) (by
    norm_num)
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨Cct, hCct, hCenter⟩ := hCenter lam hlam (hlam₀.trans (min_le_right ..))
    h₀ hh₀ hh₀' Z (zero_le_one.trans hZ)
  obtain ⟨Ce, Be, hCe, hBe, hOptions⟩ := typA_option_and_ends F hU P hP μ hμ h₀ hh₀ hh₀'
  let Cpl := Ce
  let Bpl := max Be A₀
  let D₁ := max 1 Cct
  refine ⟨Cpl, Bpl, D₁, zero_lt_one.trans_le hCe, hBe.trans_le (le_max_left ..),
    le_max_left .., ?_⟩
  intro D₀ D hD₀ hD
  have hD₀' := (le_max_left 1 Cct).trans hD₀
  have hD' : 1 ≤ D := by linarith
  let δ : ℝ := 1 / 200
  obtain ⟨σ, c₅, C₅, hσ, hc₅, hC₅, k₅, hGoodA⟩ :=
    hGood 4 D₀ (1 / 16) (δ / 4) (by decide) hD₀' (by norm_num) (by norm_num) (by norm_num [δ])
  refine ⟨min 1 σ, lt_min zero_lt_one hσ, min_le_left .., ?_⟩
  intro b hb hb'
  obtain ⟨σ', c₆, C₆, hσ', hc₆, hC₆, k₆, hGoodB⟩ :=
    hGood 4 D₀ (b / 10) (δ / 4) (by decide) hD₀' (by positivity) (by linarith) (by norm_num [δ])
  obtain ⟨CZ, hCZ, hWindow⟩ := hWindow A₀ hA₀ Z (zero_le_one.trans hZ)
  obtain ⟨g, hg, hGrowth⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have ha : 0 < 1 / 20 - h₀ / 4 := by linarith
  obtain ⟨hbar, hhbar, hWindowError⟩ :=
    typA_window_error h₀ b CZ B' (1 / 20 - h₀ / 4) (g ^ 2) hh₀ hb hCZ ha (by positivity)
  refine ⟨min 1 σ', lt_min zero_lt_one hσ', min_le_left .., hbar, hhbar, ?_⟩
  intro h hh hh' hh''
  obtain ⟨kWindowError, hWindowError⟩ := hWindowError h hh hh'
  obtain ⟨η, hη, hη₁, kAnnulus, hAnnulus⟩ :=
    typA_annulus_failures_le F μ h₀ δ 100 hh₀ hh₀' (by norm_num [δ]) (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro pstar CT hpstar hCT
  obtain ⟨Bguard, hGuard⟩ := guardSafe_of_tail F hU P hP μ hμ h₀ hh₀ hh₀'
    c₁ uStar ε Cε hc₁ huStar huStar' hε hε1 hCεpos htail lam hlam Z D hZ hD' η pstar hη hpstar CT
    hCT
  refine ⟨max 1 Bguard, le_max_left .., ?_⟩
  intro B hB
  obtain ⟨kGuard, hGuard⟩ := hGuard B ((le_max_right ..).trans hB)
  obtain ⟨Cs, hCs, ks, hShell⟩ := hShell D hD'
  obtain ⟨Cc, hCc, kc, hCenter⟩ := hCenter
  obtain ⟨Cw, hCw, kw, hWindow⟩ := hWindow 1 zero_lt_one 100 (by norm_num)
  obtain ⟨Co, hCo, ko, hOptions⟩ := hOptions Cpl Bpl le_rfl (le_max_left ..)
  let eMass := min c₅ c₆ / 4
  have heMass : 0 < eMass := by dsimp [eMass]; exact div_pos (lt_min hc₅ hc₆) (by norm_num)
  obtain ⟨Cm, hCm, km, hMass⟩ := hMass eMass heMass
  obtain ⟨kref, hRef⟩ := refProblem_data F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨kg, hGeom⟩ := typA_sample_geometry F hU P hP μ hμ h₀ hh₀'
  obtain ⟨kAtt, hAtt⟩ := typA_ae_pair_attainment F hU P hP μ hμ
  obtain ⟨kWeight, hWeight⟩ := typA_pairWeight_power_le F hU P hP μ hμ B₀ 1
    (zero_le_one.trans ((le_max_left ..).trans hB₀)) zero_lt_one
  let cU := min (min c₅ c₆ - eMass) 90
  have hcU : 0 < cU := by
    refine lt_min ?_ (by norm_num)
    have hpos := lt_min hc₅ hc₆
    dsimp [eMass]
    linarith only [hpos]
  let C := Cm * (2 * (C₅ + C₆)) + 36 * (Cs + 6 + 2 * (Cw + Co + Cc))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨cU, C, hcU, hC, 2 + k₅ + k₆ + kWindowError + kAnnulus + kGuard + ks + kc + kw +
    ko + km + kref + kg + kAtt + kWeight, ?_⟩
  intro k hk t ht x hx pr hq hm₁ hm₂ hgrp hgrpW hgrpSep hprice hprice₀ Test T E Sstar hmatch
  have hk₁ : 1 ≤ k := by omega
  let L := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let m₀ := respLayers (h₀ / 100) k
  let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let u (e : Bool) := if e then 0 else x
  let O (e : Bool) := siteSet h₀ (k ^ 20) L d (p e).m
  have hdata (e : Bool) : |u e| ≤ 1 ∧ (p e).q = respTilt μ k t (u e) ∧ m₀ ≤ (p e).m ∧
      (p e).m < 2 * m₀ ∧ (∀ J, ((p e).grp J).Nonempty) ∧
      (∀ J, ∀ y ∈ (p e).grp J, |(y : ℝ)| ≤ n ^ (h₀ / 20000) * scaleW μ n t) ∧
      (∀ y ∈ (p e).grp .A, ∀ y' ∈ (p e).grp .B, n ^ (-(h₀ / 20000)) * scaleW μ n t ≤ (y' : ℝ) - y) ∧
      (∀ J, ∀ y ∈ (p e).grp J, 0 ≤ (p e).price J y) ∧
      (∀ J, ∃ y ∈ (p e).grp J, (p e).price J y = 0) := by
    cases e
    · exact ⟨hx, hq, hm₁, hm₂, hgrp, hgrpW, hgrpSep, hprice, hprice₀⟩
    · exact ⟨by norm_num [u], hRef k (by omega) t ht⟩
  have htestA (e : Bool) := hGoodA k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1 (hdata e).2.2.2.2.1
    (hdata e).2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.2.1
    (hdata e).2.2.2.2.2.2.2.2
  have htestB (e : Bool) := hGoodB k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1 (hdata e).2.2.2.2.1
    (hdata e).2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.2.1
    (hdata e).2.2.2.2.2.2.2.2
  have hmass (e : Bool) := hMass k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1 (hdata e).2.2.2.2.1
    (hdata e).2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.2.1
    (hdata e).2.2.2.2.2.2.2.2
  obtain ⟨hd, hStart, hlog⟩ := hGeom k (by omega) t ht
  have hoptions (e : Bool) := hOptions k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1 (hdata e).2.2.2.2.1
    (hdata e).2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.2.1
    (hdata e).2.2.2.2.2.2.2.2 hd
  have hcenter (e : Bool) := hCenter k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1
    (fun J y hy => ((hdata e).2.2.2.2.2.1 J y hy).trans hStart)
  have hwindow (e : Bool) := hWindow k (by omega) t ht (u e) (hdata e).1 (p e)
    (hdata e).2.1 (hdata e).2.2.1 (hdata e).2.2.2.1 (hdata e).2.2.2.2.1
    (hdata e).2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.1 (hdata e).2.2.2.2.2.2.2.1
    (hdata e).2.2.2.2.2.2.2.2
  have hm₀ : 1 ≤ m₀ := repair_one_le_respLayers hk₁ _
  have hm₀' : m₀ ≤ k ^ 20 := repair_respLayers_le hk₁ (by linarith)
  have hm (e : Bool) : (p e).m ≤ 2 * k ^ 20 :=
    (hdata e).2.2.2.1.le.trans (Nat.mul_le_mul_left 2 hm₀')
  have hkpos : 0 < k := by omega
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (one_le_pow₀ hk₁ : 1 ≤ L)
  have hA := hAtt k (by omega) t ht x hx (h₀ / 100) pr hq (hm₀.trans hm₁) hgrp
  let R := markRadii h₀ k
  let Shell (o ō : Site) (r : ℕ) := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r
  let Guard (o ō : Site) (r : ℕ) := guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō r)
  let Over (A : ℕ → Set PairSample) : Set PairSample :=
    {z | δ * R.card < ((R.filter fun r => z ∉ A r).card : ℝ)}
  have hShellProb (o : Site) (ho : o ∈ O false) (ō : Site) (hō : ō ∈ O true) :
      pairLaw F (Over (Shell o ō)) ≤ ENNReal.ofReal (Cs * n ^ (-100 : ℝ)) := by
    refine (measure_mono ?_).trans (hShell k (by omega) t ht pr.m hm₁ hm₂)
    exact fun z hz => ⟨o, ho, ō, hō, hz⟩
  have hTestProb (o : Site) (ho : o ∈ O false) (ō : Site) (hō : ō ∈ O true) :
      pairLaw F (Over (Test o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 : ℝ)) := by
    have hBound := hAnnulus k (by omega) t o ō (fun r => (Test o ō r)ᶜ) (by
      intro r hr
      have H := hmatch o ho ō hō r hr
      exact typA_annulus_compl F hη.le hη₁.le H.1 H.2.2.1 H.2.1)
    simpa only [Over, R, Set.mem_compl_iff] using hBound
  have hGuardProb (o : Site) (ho : o ∈ O false) (ō : Site) (hō : ō ∈ O true) :
      pairLaw F (Over (Guard o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 : ℝ)) := by
    have hBound := hAnnulus k (by omega) t o ō (fun r => (Guard o ō r)ᶜ) (by
      intro r hr
      have H := hmatch o ho ō hō r hr
      obtain ⟨hm, hl, hp⟩ := hGuard k (by omega) t ht pr.m hm₁ hm₂
        o ho ō hō r hr (T o ō r) H.2.2.2.2.1
      exact typA_annulus_compl F hη.le hη₁.le hm hl hp)
    simpa only [Over, R, Set.mem_compl_iff] using hBound
  exact typA_mass_of_events F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B'
    g A₀ Cct 1 pstar B Test T c₅ c₆ C₅ C₆ Cm Cs Co Cw Cc eMass hkpos hh₀.le (zero_le_one.trans hZ)
    hh hh'' (by linarith only [hb', hD']) hg.le (le_max_right ..) hCe (le_max_right ..)
    hC₅.le hC₆.le hCm.le hCs.le hCo.le hCw.le hCc.le hm hlog
    (fun r hr => (hGrowth t ht L r hLR hr).1)
    (hWindowError k (by omega)) htestA htestB hmass
    (by simpa only [Nat.cast_pow, Int.cast_natCast] using hwindow) hoptions hcenter hA
    (hWeight k (by omega) t ht h₀ pr) hShellProb hTestProb hGuardProb

open Classical in
/-- The mass bound of Proposition x:typical, conditional on the good-marks, window and
first-moment estimates. The constants follow the schedule in pl:5000–5004. -/
theorem typical_mass_of_useful_of_inputs
    (h_marks_good : TypicalGoodMarksInput)
    (h_marks_window : TypicalWindowInput)
    (h_mass_bound_of_useful : TypicalFirstMomentInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
    ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
    ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
    ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ cU C : ℝ, 0 < cU ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z
        Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-cU)) :=
  typical_mass_of_useful_of_inputs_core h_marks_good h_marks_window h_mass_bound_of_useful F hU P
    hP μ hμ

end FPPCurvature
