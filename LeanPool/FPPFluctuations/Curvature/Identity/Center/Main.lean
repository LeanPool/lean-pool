/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Bootstrap
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Offsets
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Portion
import LeanPool.FPPFluctuations.Curvature.Identity.Center.StepBudget
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Dyadic
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Enclosing
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Halves
import LeanPool.FPPFluctuations.Curvature.Identity.Center.LocalTests
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Radii
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Regime
import LeanPool.FPPFluctuations.Curvature.Identity.Center.SideGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Center.TestErrors
import LeanPool.FPPFluctuations.Curvature.Identity.Center.WholeVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Visit
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The deterministic center and motion estimates (pl:3776–3803). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The statement assumed as `h_joinedTests_of_shellZ_le` in `center_of_shellZ_le_of_inputs`. -/
private abbrev JoinedTestsOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω

/-- The statement assumed as `h_displacement_iterate` in `center_of_shellZ_le_of_inputs`. -/
private abbrev DisplacementIterateInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t)

/-- The statement assumed as `h_compact_and_short_of_shellZ_le` in
`center_of_shellZ_le_of_inputs`. -/
private abbrev CompactAndShortOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0
      ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
      →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
      →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π)

/-- The statement assumed as `h_scaleR_envelopeB_rough_of_useful` in
`center_of_shellZ_le_of_inputs`. -/
private abbrev ScaleREnvelopeBRoughOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
    ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
      c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
      scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
      envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ)

/-- The statement assumed as `h_scaleR_growth` in `center_of_shellZ_le_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`center_of_shellZ_le_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The conclusion of `center_of_shellZ_le_of_inputs`. -/
private abbrev CenterOfShellZLeOfInputsConclusion (μ : PtNorm 1) : Prop :=
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R A₀ : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
        EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤ 2 * sStar
        →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))

/-- The proof of `center_of_shellZ_le_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem center_of_shellZ_le_of_inputs_core
    (h_joinedTests_of_shellZ_le : JoinedTestsOfShellZLeInput)
    (h_displacement_iterate : DisplacementIterateInput)
    (h_compact_and_short_of_shellZ_le : CompactAndShortOfShellZLeInput)
    (h_scaleR_envelopeB_rough_of_useful : ScaleREnvelopeBRoughOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    CenterOfShellZLeOfInputsConclusion μ := by
  unfold CenterOfShellZLeOfInputsConclusion
  obtain ⟨ρ₁, hρ₁, hρ₁', hContract⟩ := h_displacement_iterate F hU P hP μ hμ
  let ρ₂ := (ρ₁ + 1) / 2
  let ρ₃ := (ρ₂ + 1) / 2
  have hρ₁₂ : ρ₁ < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₂₁ : ρ₂ < 1 := by dsimp [ρ₂]; linarith
  have hρ₂₃ : ρ₂ < ρ₃ := by dsimp [ρ₃]; linarith
  have hρ₃₁ : ρ₃ < 1 := by dsimp [ρ₃]; linarith
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ₁₂
  have hρ₃ : 0 < ρ₃ := hρ₂.trans hρ₂₃
  obtain ⟨u₀, ε₂, hu₀, hε₂, hContract⟩ := hContract ρ₂ hρ₁₂ hρ₂₁
  obtain ⟨p₀, p, profileLower, K, profileRange, hp₀, hp, _, hK, _, hProfile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hp₁ : 1 ≤ p := hp₀.le.trans hp
  obtain ⟨ξ, roughLower, G, hξ, _, _, hG, hRough⟩ :=
    h_scaleR_envelopeB_rough_of_useful F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c, hc, hGrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨γ, hγ, hγ', hGeo, hγξ⟩ :=
    center_choose_gamma hρ₃ hρ₃₁ hξ (zero_lt_one.trans_le hp₁)
  let bγ := (2 : ℝ) ^ γ
  have hbγ : 1 ≤ bγ := Real.one_le_rpow (by norm_num) hγ.le
  let e := min (ε₂ / 4) (1 / 20)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e < 1 / 10 := (min_le_right ..).trans_lt (by norm_num)
  have he3 : 3 * e < ε₂ := by
    have hh := min_le_left (ε₂ / 4) (1 / 20 : ℝ)
    linarith only [hh, hε₂]
  obtain ⟨Ci, l₀, hCi, hl₀, hContract⟩ := hContract (3 * e) (by positivity) he3
  intro c₁ uStar hc₁ huStar huStar'
  let u := uStar / 2
  let us := min u₀ (u / 2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hus : 0 < us := lt_min hu₀ (by positivity)
  obtain ⟨εj, hεj, hJoin⟩ := h_joinedTests_of_shellZ_le F hU P hP μ hμ
    c₁ uStar hc₁ huStar huStar' γ e hγ hγ' he he'
  obtain ⟨εc, hεc, hCompact⟩ := h_compact_and_short_of_shellZ_le F hU P hP μ hμ
    c₁ uStar hc₁ huStar huStar'
  refine ⟨min εj εc, lt_min hεj hεc, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lamj, hlamj, hJoin⟩ := hJoin ε hε (hε'.trans_le (min_le_left ..)) Cε hCε
  obtain ⟨lamc, hlamc, hCompact⟩ := hCompact ε hε (hε'.trans_le (min_le_right ..)) Cε hCε
  refine ⟨min lamj lamc, lt_min hlamj hlamc, ?_⟩
  intro lam hlam hlam' lam₁ lam₂ υ hlam₁ hlam₁₂ hlam₂ hυ hυ' B Z R A₀ hB hZ hR hA₀
  have hυlam : υ < lam₁ := by linarith only [hυ', hlam₁]
  have hυ₁ : υ ≤ 1 := by linarith only [hυ', hlam₁₂, hlam₂]
  obtain ⟨c₂, q, hc₂, hq, kJoin, hJoin⟩ := hJoin lam hlam (hlam'.trans (min_le_left ..))
  specialize hCompact lam hlam (hlam'.trans (min_le_right ..))
  let H₀ := 2 + 2 * (R + 3)
  have hH₀ : 1 ≤ H₀ := by dsimp [H₀]; linarith only [hR]
  obtain ⟨E, hE, hErrors⟩ :=
    center_joined_error_at_step hγ (hγ'.le.trans (by norm_num)) hq hc hH₀ hZ
  obtain ⟨D, H, hD, hH, hStep⟩ := center_displacement_step_budget (u := us) (ρ := ρ₂)
    (q := q) μ (show 0 < c₂ / 2 by positivity) hE (show 0 ≤ B by linarith only [hB])
    hK hp₁ hq.le he.le (he'.le.trans (by norm_num)) hCi
  obtain ⟨J, hJ, hDyadic⟩ :=
    center_iterate_controlled H q ρ₂ ρ₃ bγ hH.le hq.le hρ₂.le hρ₂₃ hbγ hGeo
  let D' := max D 1
  have hD' : 0 < D' := hD.trans_le (le_max_left ..)
  have hD'₁ : 1 ≤ D' := le_max_right ..
  obtain ⟨jBase, hjBase⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  let bs := (2 : ℝ) ^ jBase
  have hbs : 1 ≤ bs := one_le_pow₀ (by norm_num)
  let aa := bs ^ γ
  have haa : 1 ≤ aa := Real.one_le_rpow hbs hγ.le
  let V := 1 + J * aa ^ 2
  have hV : 0 < V := by dsimp [V]; positivity
  let Box := max (1 + bs) (R + bs * V)
  have hBox : 2 ≤ Box := (show 2 ≤ 1 + bs by linarith only [hbs]).trans (le_max_left ..)
  obtain ⟨Cbox, hCbox, kBox, hBoxTest⟩ := hCompact Box hBox
  let Box' := max Box (Cbox * (1 + Z) ^ Cbox + B)
  have hBox' : 2 ≤ Box' := hBox.trans (le_max_left ..)
  obtain ⟨Cfinal, hCfinal, kFinal, hFinal⟩ := hCompact Box' hBox'
  obtain ⟨kLayer, hLayer⟩ := center_eventually_layer hc hu l₀
  let big := max 6 (2 * Box')
  have hbig : 0 ≤ big := (by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left ..)
  obtain ⟨kRadius, hRadius⟩ := center_eventually_radius hυ hυlam big bs 1 hbig
  have hnTop : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨kTerminal, hTerminal⟩ := eventually_atTop.mp (hnTop.eventually
    (center_dyadic_terminal_decay hρ₃ hρ₃₁ hυ (zero_lt_one.trans_le hbs) A₀))
  have hγυ : 2 * υ * γ * p < ξ := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hυ₁ (by norm_num : 0 ≤ (2 :
    ℝ)))
      (mul_nonneg hγ.le (zero_le_one.trans hp₁))
    linarith only [hh, hγξ]
  obtain ⟨kSmall, hSmall⟩ := eventually_atTop.mp (hnTop.eventually
    (center_bootstrap_small_slope hp₁ hJ hD' (show 0 < G ^ 2 / us by positivity) hγ hυ hγυ A₀))
  let k₀ := max kJoin (max kBox (max kFinal (max kLayer (max kRadius (max kTerminal kSmall)))))
  refine ⟨Cfinal * (1 + Z) ^ Cfinal, by positivity, k₀, ?_⟩
  exact center_estimate_at_visit μ ρ₁ hρ₃ u₀ ε₂ p₀ p profileLower K
    profileRange hp hProfile hp₁ ξ roughLower G hξ hRough c hGrowth γ hγ he he'
    Ci l₀ hContract c₁ uStar hu hus ε Cε lam lam₁ lam₂ υ B Z R A₀ hB hZ hR c₂ q
    hc₂ kJoin hJoin E hErrors D H hStep J hDyadic hD' hD'₁ jBase hjBase hbs haa
    hV hBox Cbox kBox hBoxTest Cfinal kFinal hFinal kLayer hLayer kRadius
    hRadius kTerminal hTerminal kSmall hSmall

/-- Lemma l:center, conditional on the published inputs from CG-JOINED, CG-CONTRACT,
CG-COMPACT, CC-FINAL, CD-SWAP, and CE-SCALE. -/
theorem center_of_shellZ_le_of_inputs
    (h_joinedTests_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 →
    ∀ γ ε' : ℝ, 0 < γ → γ < 1 / 40 → 0 < ε' → ε' < 1 / 10 → ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (r Z : ℝ),
      ((k : ℝ) ^ 19) ≤ r → r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → 0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      ∀ s : ℝ, ((k : ℝ) ^ 19) ≤ s → s ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        TestsWithError μ t ((k ^ 19)) (i₀ - ⌊s / (k ^ 19)⌋₊) (i₀ + ⌊s / (k ^ 19)⌋₊) (2 * s) c₂
          (uStar / 2) ε'
          (fun l x y => C * (Z + Real.log (profileH μ t (y₀ - t * (i₀ * (k ^ 19))) s x y)) ^ C *
            chiRatio s r ^ γ * (1 + s / l) ^ γ * scaleR μ l t) ω)
    (h_displacement_iterate : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t))
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ), 0
      ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i y)|
              ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j w)|
              ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
      →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
      →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_scaleR_envelopeB_rough_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T),
    ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
      c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
      scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
      envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ lam₁ lam₂ υ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ B Z R A₀ : ℝ, 2 ≤ B → 0 ≤ Z → 0 < R → 0 < A₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ j ∈ radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂,
    ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
      uStar ε Cε lam i₀
          ((2 : ℝ) ^ j * (k ^ 19)) ω ≤ ENNReal.ofReal Z →
      ∀ (a b : ℤ) (y w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((k ^ 19)) a y)
          (cutSite ((k ^ 19)) b w)), IsLayeredWalk ((k ^ 19)) a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        cutReduced μ t ((k ^ 19)) ω a b y w + ((B * scaleR μ ((2 : ℝ) ^ j * (k ^ 19)) t : ℝ) :
        EReal) →
      ∀ (m₀ : ℕ) (i' : ℤ), m₀ ≤ π.length → (π.getVert m₀).1 = i' * (k ^ 19) →
      let r : ℝ := (2 : ℝ) ^ j * (k ^ 19)
      let o := cutSite ((k ^ 19)) i₀ y₀
      let sStar : ℝ := r * ((k : ℝ) ^ 20) ^ υ
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ R →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * sStar ≤ (σ * ((if σ = 1 then b else a) - i') * (k ^ 19) : ℝ) →
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤ 2 * sStar
        →
          |lineOffset t 0 (cutSite ((k ^ 19)) c (walkCutHeight ((k ^ 19)) c π) - π.getVert m₀)| ≤
            Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleW μ (σ * (c - i') * (k ^ 19) : ℝ) t) →
        let OnSide := fun m : ℕ => m ≤ π.length ∧ 0 ≤ σ * ((m : ℤ) - m₀) ∧
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ B * r
        (∀ m, OnSide m → |scaledY μ t o r (π.getVert m)| ≤ C) ∧
        (∀ m m', OnSide m → OnSide m' → m ≤ m' →
          |segmentReduced μ t ω π m m'| ≤ C * scaleR μ r t) ∧
        (∀ m m', OnSide m → OnSide m' → ∀ v : ℝ, v ≤ 1 →
          |scaledU o r (π.getVert m') - scaledU o r (π.getVert m)| ≤ v →
            |scaledY μ t o r (π.getVert m') - scaledY μ t o r (π.getVert m)| ≤
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ)) :=
  center_of_shellZ_le_of_inputs_core h_joinedTests_of_shellZ_le h_displacement_iterate
    h_compact_and_short_of_shellZ_le h_scaleR_envelopeB_rough_of_useful h_scaleR_growth
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ

end FPPCurvature
