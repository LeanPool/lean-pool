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
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionEvents
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionArray
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Optional
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Continuation
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.LagLower
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.LagUpper
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.RepairedCrossing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OrdinaryOption
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith

/-! The option minima at each layer differ from the ordinary class minima by a layer-scale error. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The statement assumed as `h_whole_holdsWOP` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev WholeHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}

/-- The statement assumed as `h_continuation_eq_iInf_layeredWalk` in
`lagValues_near_lagMin_of_inputs`. -/
private abbrev ContinuationEqIInfLayeredWalkInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal)

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`lagValues_near_lagMin_of_inputs`. -/
private abbrev RespTiltSlopeScalesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

/-- The statement assumed as `h_scaleU_le_rpow_of_useful` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev ScaleULeRpowOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)

/-- The statement assumed as `h_scaleR_growth` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_intervalZ_tail_and_freq` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev IntervalZTailAndFreqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D))

/-- The statement assumed as `h_intervalTests_of_intervalZ_le` in
`lagValues_near_lagMin_of_inputs`. -/
private abbrev IntervalTestsOfIntervalZLeInput : Prop :=
    ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω

/-- The statement assumed as `h_kernelPrice_eq_tangentLine` in `lagValues_near_lagMin_of_inputs`.
-/
private abbrev KernelPriceEqTangentLineInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`lagValues_near_lagMin_of_inputs`. -/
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

/-- The statement assumed as `h_ae_levelMin_eq` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev AeLevelMinEqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))

/-- The statement assumed as `h_ae_existsUnique_isLexOptimal` in
`lagValues_near_lagMin_of_inputs`. -/
private abbrev AeExistsUniqueIsLexOptimalInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤

/-- The statement assumed as `h_optionMin_eq_iInf_optionValue` in
`lagValues_near_lagMin_of_inputs`. -/
private abbrev OptionMinEqIInfOptionValueInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (J : Cls) (ω aux : Config 1) (i : ℕ) (_hi : i < pr.m) (κ : OptionKind) (y w : ℤ)
    (_hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥),
    optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (W : OptionWalk L d pr.m i κ) (_ : W.y₁ = y ∧ W.y₂ = w), optionValue μ t L d pr J ω aux W

/-- The statement assumed as `h_marks_units` in `lagValues_near_lagMin_of_inputs`. -/
private abbrev MarksUnitsInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t

/-- The statement assumed as `h_arrival_eq_iInf_layeredWalk` in `lagValues_near_lagMin_of_inputs`.
-/
private abbrev ArrivalEqIInfLayeredWalkInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
      (ω : Config 1) (c : ℕ) (y : ℤ),
      arrival μ t L pr J ω c y =
        ⨅ (y₀ : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
          (_ : IsLayeredWalk L 0 c π),
          arrival μ t L pr J ω 0 y₀ + ((kernelCost μ t ω π : ℝ) : EReal)

/-- The conclusion of `lagValues_near_lagMin_of_inputs`. -/
private abbrev LagValuesNearLagMinOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
    (h₀ : ℝ) : Prop :=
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
          |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤
            Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t

private theorem lagValues_near_lagMin_of_inputs_core_part1
    (_h_continuation_eq_iInf_layeredWalk : ContinuationEqIInfLayeredWalkInput)
    (h_arrival_eq_iInf_layeredWalk : ArrivalEqIInfLayeredWalkInput) (μ : PtNorm (1 : ℕ))
    (_h₀ Bmin Bcont B K : ℝ) (ka kl : ℕ) :
    let A : ℝ := max K (max Bmin Bcont)
    let B' : ℝ := A + (1 : ℝ)
    ∀ (ke : ℕ) (km : ℕ) (kc : ℕ) (kr : ℕ) (k : ℕ)
      (_hk : max (1 : ℕ) (max ka (max kl (max ke (max km (max kc kr))))) ≤ k) (t : ℝ)
      (pr : LayerProblem) (_hk₁ : (1 : ℕ) ≤ k),
    let L : ℕ := k ^ (19 : ℕ)
    let n : ℕ := k ^ (20 : ℕ)
    let d : ℕ := respShift μ k t
    let ℓ : ℝ := Real.log ((↑k : ℝ) ^ (20 : ℕ))
    let Q : ℝ := scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t
    let E : ℝ := ℓ ^ K * Q
    let Econt : ℝ := ℓ ^ Bcont * Q
    let Emin : ℝ := ℓ ^ Bmin * Q
    let _R : ℝ := ℓ ^ B * scaleW μ ((↑k : ℝ) ^ (19 : ℕ)) t
    let H : ℝ := ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)
    ∀ (_hH₀ : (0 : ℝ) ≤ H) (_hQ : (0 : ℝ) ≤ Q) (_hℓ : (1 : ℝ) ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)))
      (_h2 : (2 : ℝ) * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ A ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B')
      (_hEA : (2 : ℝ) * ℓ ^ A * Q ≤ ℓ ^ B' * Q) (_hAbsorb : ∀ a ≤ A, ℓ ^ a * Q ≤ ℓ ^ B' * Q)
      (_hEcont : Econt ≤ ℓ ^ B' * Q) (_hEmin : Emin ≤ ℓ ^ B' * Q) (_hE : (2 : ℝ) * E ≤ ℓ ^ B' * Q)
      (Gm : Set RSample) (Gc : Set RSample) (Gr : Set RSample)
      (_hd : (↑(respShift μ k t) : ℝ) ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ)) (T : Set RSample)
      (_hTgood : ∀ ω ∈ T, ((∀ (J : Cls) (i : ℕ), (1 : ℕ) ≤ i → i ≤ pr.m → ∀ (y : ℤ), arrival μ t (k
          ^ (19 : ℕ)) pr J (primaryField ω) i y ≠ ⊥ ∧ arrival μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) i y ≠ ⊤) ∧ (∀ i ≤ pr.m, ∀ (y : ℤ), continuation μ t (k ^ (19 : ℕ)) pr
          (primaryField ω) i y ≠ ⊥ ∧ continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) i y ≠ ⊤)
          ∧ (∀ (J : Cls), ∀ i ≤ pr.m, levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) = ⨅ (y :
          ℤ), arrival μ t (k ^ (19 : ℕ)) pr J (primaryField ω) i y + continuation μ t (k ^ (19 :
          ℕ)) pr (primaryField ω) i y) ∧ ∀ (J : Cls), levelMin μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) = (↑(groupValue (k ^ (19 : ℕ)) pr.m pr.q (pr.grp J) (pr.price J) (0 :
          ℤ) (primaryField ω) - (↑pr.m : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ) * dualSlopeCost μ (deriv
          (slopeCost μ) t)) : EReal)) ∧ ∀ (J : Cls), (∃! W : FullWalk (k ^ (19 : ℕ)) pr.m,
          IsLexOptimal μ t (k ^ (19 : ℕ)) pr J ω W) ∧ levelMin μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) ≠ ⊥ ∧ levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) ≠ ⊤)
      (ω : RSample) (_hω : ω ∈ Gm ∩ Gc ∩ Gr ∩ T) (i : ℕ) (_hi : i < pr.m) (b : ℝ),
    let Ω : Config (1 : ℕ) := primaryField ω
    let M : Cls → ℝ := fun (J : Cls) ↦ (levelMin μ t L pr J Ω).toReal
    let v : ℝ := min (M Cls.A) (M Cls.B + b)
    ∀ (_hM : ∀ (J : Cls), levelMin μ t L pr J Ω = (↑(M J) : EReal))
      (_hv : lagMin μ t L pr Ω b = (↑v : EReal))
      (_hpl : (↑(min (M Cls.A) (M Cls.B + b) - Emin) : EReal) ≤ vPlus μ t (k ^ (19 : ℕ)) d pr ω i
          b)
      (_hml : (↑(min (M Cls.A) (M Cls.B + b) - Emin) : EReal) ≤ vMinus μ t (k ^ (19 : ℕ)) d n pr ω
          i b) (J : Cls) (_hwin : M J + repairLagCharge J b = v)
      (W : OptionWalk L d pr.m i repairOrdinaryKind)
      (_hW : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (↑(M J) : EReal))
      (_hord : OptionKind.IsExtAdmissible n repairOrdinaryKind)
      (_hcross : ∀ i < pr.m, ∀ (κ : OptionKind), OptionKind.IsExtAdmissible (k ^ (20 : ℕ)) κ → ∀
          (y w : ℤ), |(↑y : ℝ)| ≤ (3 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℕ) → |(↑w : ℝ) - (↑y : ℝ)
          - t * (↑k : ℝ) ^ (19 : ℕ)| ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B * scaleW μ ((↑k : ℝ) ^
          (19 : ℕ)) t → (↑(-(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ K * scaleR μ ((↑k : ℝ) ^ (19 : ℕ))
          t)) : EReal) ≤ layerKernel μ t (k ^ (19 : ℕ)) (↑i : ℤ) (OptionKind.field (k ^ (19 : ℕ))
          t (respShift μ k t) (↑i : ℤ) κ (primaryField ω) (auxField ω)) y w ∧ layerKernel μ t (k ^
          (19 : ℕ)) (↑i : ℤ) (OptionKind.field (k ^ (19 : ℕ)) t (respShift μ k t) (↑i : ℤ) κ
          (primaryField ω) (auxField ω)) y w ≤ (↑(Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ K * scaleR μ
          ((↑k : ℝ) ^ (19 : ℕ)) t) : EReal))
      (_hpre : ∀ z ∈ W.pre.support, |(↑(z.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (2
          : ℕ))
      (_hmot : ∀ z ∈ W.mid.support, |lineOffset t (0 : ℝ) (z - cutSite (k ^ (19 : ℕ)) (↑i : ℤ)
          (W.y₁ - boolShift (respShift μ k t) repairOrdinaryKind.dispCut))| + (↑(respShift μ k t)
          : ℝ) ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B * scaleW μ ((↑k : ℝ) ^ (19 : ℕ)) t)
      (_hcnt : ∀ (y : ℤ), continuation μ t L pr Ω (i + (1 : ℕ)) y = ⨅ (y₁ : ℤ), ⨅ (π :
          (latticeGraph (1 : ℕ)).Walk (cutSite L (↑(i + (1 : ℕ)) : ℤ) y) (cutSite L (↑pr.m : ℤ)
          y₁)), ⨅ (_ : IsLayeredWalk L (↑(i + (1 : ℕ)) : ℤ) (↑pr.m : ℤ) π), (↑(kernelCost μ t Ω π)
          : EReal) + (↑(-((pr.q - deriv (slopeCost μ) t) * (↑y₁ : ℝ))) : EReal))
      (_hpu : vPlus μ t L d pr ω i b ≤ (↑(v + Econt) : EReal)),
    ∃ (vp : ℝ) (vm : ℝ) (v : ℝ), vPlus μ t (k ^ (19 : ℕ)) (respShift μ k t) pr ω i b = (↑vp :
        EReal) ∧ vMinus μ t (k ^ (19 : ℕ)) (respShift μ k t) (k ^ (20 : ℕ)) pr ω i b = (↑vm :
        EReal) ∧ lagMin μ t (k ^ (19 : ℕ)) pr (primaryField ω) b = (↑v : EReal) ∧ |vp - v| ≤
        Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B' * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t ∧ |vm - v| ≤
        Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B' * scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t := by
  intro A B' ke km kc kr k hk t pr hk₁ L n d ℓ Q E Econt Emin R H hH₀ hQ hℓ h2 hEA hAbsorb hEcont
    hEmin hE Gm Gc Gr hd T hTgood ω hω i hi b Ω M v hM hv hpl hml J hwin W hW hord hcross hpre
      hmot hcnt hpu
  classical
  let e : Bool := decide (LabelOne μ t L pr Ω i b W.y₁)
  let κ : OptionKind := ⟨some (truncCut n (cutoff μ t L pr Ω i b)), e, false⟩
  have hκ : κ.IsExtAdmissible n := repair_lagKind_admissible μ t L n pr Ω i b e
  have hlabel : labelShift μ t L d pr Ω i b W.y₁ = boolShift d e := by
    unfold labelShift
    by_cases h : LabelOne μ t L pr Ω i b W.y₁ <;> simp [e, boolShift, h]
  have hy₁ : |(W.y₁ : ℝ)| ≤ H := hpre _ W.pre.end_mem_support
  have hy₁' : |((W.y₁ - boolShift d e : ℤ) : ℝ)| ≤ 3 * H := by
    have h := abs_sub_le (W.y₁ : ℝ) 0 (boolShift d e : ℝ)
    simp only [sub_zero, zero_sub, abs_neg] at h
    have hh := (repair_abs_boolShift_le e).trans hd
    rw [Int.cast_sub]
    linarith only [h, hy₁, hh, hH₀]
  have hoff := hmot _ W.mid.end_mem_support
  rw [repair_lineOffset_crossing] at hoff
  change |(W.y₂ : ℝ) - (W.y₁ - 0 : ℤ) - t * L| + d ≤ R at hoff
  rw [sub_zero] at hoff
  have hshifted := (repair_crossing_offsets (t := t) (L := L) (d := d) hκ W.y₁ W.y₂).2.trans hoff
  have hx₀ : |(W.y₂ : ℝ) - W.y₁ - t * L| ≤ R := (le_add_of_nonneg_right (Nat.cast_nonneg d)).trans
    hoff
  have hx₁ : |(W.y₂ : ℝ) - (W.y₁ - boolShift d e : ℤ) - t * L| ≤ R := by
    simpa only [κ, boolShift, Bool.false_eq_true, ite_false, Int.cast_zero, add_zero, Int.cast_sub]
      using hshifted
  have hlo := (hcross i hi repairOrdinaryKind hord W.y₁ W.y₂ (hy₁.trans (by linarith only [hH₀]))
    (by simpa only [L, Nat.cast_pow] using hx₀)).1
  rw [repair_ordinaryKind_field] at hlo
  have hhi := (hcross i hi κ hκ (W.y₁ - boolShift d e) W.y₂ hy₁'
    (by simpa only [L, Nat.cast_pow] using hx₁)).2
  have hhi' : layerKernel μ t L i (lagModField μ t L d n pr ω i b)
      (W.y₁ - labelShift μ t L d pr Ω i b W.y₁) W.y₂ ≤ (E : EReal) := by
    rw [hlabel]
    exact hhi
  have hmu := repair_vMinus_upper b W hW
    (h_arrival_eq_iInf_layeredWalk μ t L pr J Ω i W.y₁) (hcnt W.y₂) hlo hhi'
  rw [hwin] at hmu
  let vp := (vPlus μ t L d pr ω i b).toReal
  let vm := (vMinus μ t L d n pr ω i b).toReal
  have hpv : vPlus μ t L d pr ω i b = (vp : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hpu)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hpl)).symm
  have hmv : vMinus μ t L d n pr ω i b = (vm : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hmu)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hml)).symm
  rw [hpv, EReal.coe_le_coe_iff] at hpu hpl
  rw [hmv, EReal.coe_le_coe_iff] at hmu hml
  exact ⟨vp, vm, v, hpv, hmv, hv,
    abs_le.mpr ⟨by linarith only [hpl, hEmin], by linarith only [hpu, hEcont]⟩,
    abs_le.mpr ⟨by linarith only [hml, hEmin], by linarith only [hmu, hE]⟩⟩

/-- The proof of `lagValues_near_lagMin_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem lagValues_near_lagMin_of_inputs_core (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_continuation_eq_iInf_layeredWalk : ContinuationEqIInfLayeredWalkInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleU_le_rpow_of_useful : ScaleULeRpowOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_intervalTests_of_intervalZ_le : IntervalTestsOfIntervalZLeInput)
    (h_kernelPrice_eq_tangentLine : KernelPriceEqTangentLineInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_optionMin_eq_iInf_optionValue : OptionMinEqIInfOptionValueInput)
    (h_marks_units : MarksUnitsInput)
    (h_arrival_eq_iInf_layeredWalk : ArrivalEqIInfLayeredWalkInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) :
    LagValuesNearLagMinOfInputsConclusion F μ h₀ := by
  unfold LagValuesNearLagMinOfInputsConclusion
  obtain ⟨Bmin, hBmin, hMin⟩ := optionMin_near_levelMin_of_inputs h_whole_holdsWOP
    h_continuation_eq_iInf_layeredWalk h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful
    h_scaleR_growth h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
    h_kernelPrice_eq_tangentLine h_profileE_profileK_bounds_of_useful h_ae_levelMin_eq
    h_ae_existsUnique_isLexOptimal h_optionMin_eq_iInf_optionValue F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Bcont, hBcont, hCont⟩ := continuation_shift_near_of_inputs h_whole_holdsWOP
    h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le h_ae_levelMin_eq
    h_continuation_eq_iInf_layeredWalk h_kernelPrice_eq_tangentLine
      h_profileE_profileK_bounds_of_useful
    h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful h_scaleR_growth h_marks_units
    F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨B, K, _hB, hK, hEvents⟩ := repair_option_events_of_inputs h_whole_holdsWOP
    h_continuation_eq_iInf_layeredWalk h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful
    h_scaleR_growth h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
    h_kernelPrice_eq_tangentLine h_profileE_profileK_bounds_of_useful F hU P hP μ hμ h₀ hh₀ hh₀' 0
      le_rfl
  obtain ⟨ka, hAttain⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨kl, hLex⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  let A := max K (max Bmin Bcont)
  let B' := A + 1
  have hB' : 0 < B' := by dsimp [B', A]; linarith only [hK, le_max_left K (max Bmin Bcont)]
  obtain ⟨ke, hLog⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      (repair_eventually_mul_log_rpow_le (A := A) (B := B') (C := 2) (by dsimp [B']; linarith)))
  refine ⟨B', hB', fun D hD => ?_⟩
  obtain ⟨Cm, hCm, km, hg⟩ := hMin D hD
  obtain ⟨Cc, hCc, kc, hc⟩ := hCont D hD
  obtain ⟨Cr, hCr, kr, hr⟩ := hEvents D hD
  refine ⟨Cm + Cc + Cr, by positivity, max 1 (max ka (max kl (max ke (max km (max kc kr))))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hheights hsep hprices hzero
  have hk₁ : 1 ≤ k := by omega
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  let Q := scaleR μ ((k : ℝ) ^ 19) t
  let E := ℓ ^ K * Q
  let Econt := ℓ ^ Bcont * Q
  let Emin := ℓ ^ Bmin * Q
  let R := ℓ ^ B * scaleW μ ((k : ℝ) ^ 19) t
  let H := ((k : ℝ) ^ 20) ^ 2
  have hH₀ : 0 ≤ H := by positivity
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ h => h.1.le
  have hmpos : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ _).trans hm
  obtain ⟨hℓ, h2⟩ := hLog k (by omega)
  have hEA : 2 * ℓ ^ A * Q ≤ ℓ ^ B' * Q := mul_le_mul_of_nonneg_right h2 hQ
  have hAbsorb (a : ℝ) (ha : a ≤ A) : ℓ ^ a * Q ≤ ℓ ^ B' * Q := by
    have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ ha) hQ
    have htwo : ℓ ^ A * Q ≤ 2 * ℓ ^ A * Q := by
      have hnon : 0 ≤ ℓ ^ A * Q := by positivity
      linarith only [hnon]
    exact hh.trans (htwo.trans hEA)
  have hEcont : Econt ≤ ℓ ^ B' * Q := hAbsorb Bcont ((le_max_right _ _).trans (le_max_right _ _))
  have hEmin : Emin ≤ ℓ ^ B' * Q := hAbsorb Bmin ((le_max_left _ _).trans (le_max_right _ _))
  have hE : 2 * E ≤ ℓ ^ B' * Q := by
    have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hℓ (show K ≤ A from le_max_left _ _)) hQ
    exact (show 2 * E ≤ 2 * ℓ ^ A * Q by dsimp only [E]; linarith only [hh]).trans hEA
  obtain ⟨Gm, hGm, hmTail, hmin⟩ := hg k (by omega) t ht x hx pr hq hm hm' hgrp hheights hsep
    hprices hzero
  obtain ⟨Gc, hGc, hcTail, hshift⟩ := hc k (by omega) t ht x hx pr hq hm hm' hgrp hheights hsep
    hprices hzero
  obtain ⟨Gr, hGr, hrTail, hd, hgood⟩ := hr k (by omega) t ht x hx pr hq hm hm' hheights
  have hA := (measurePreserving_primaryField F hP).quasiMeasurePreserving.ae
    (hAttain k (by omega) t ht x hx pr hq hmpos hgrp)
  have hlex := hLex k (by omega) t ht x hx pr hq hmpos hgrp
  obtain ⟨T, hT, hnull, hTgood⟩ := repair_measurableWitness_of_ae (hA.and hlex)
  have ⟨hG₁, ht₁⟩ := repair_measurableWitness_inter (by positivity) (by positivity) hGm hGc hmTail
    hcTail
  have ⟨hG₂, ht₂⟩ := repair_measurableWitness_inter (by positivity) (by positivity) hG₁ hGr ht₁
    hrTail
  have ⟨hG, htail⟩ := repair_measurableWitness_inter (by positivity) le_rfl hG₂ hT ht₂
    (by rw [hnull, ENNReal.ofReal_zero])
  refine ⟨((Gm ∩ Gc) ∩ Gr) ∩ T, hG, by simpa only [add_mul, add_zero] using htail, ?_⟩
  intro ω hω i hi b
  let Ω := primaryField ω
  let M (J : Cls) := (levelMin μ t L pr J Ω).toReal
  let v := min (M .A) (M .B + b)
  have hM (J : Cls) : levelMin μ t L pr J Ω = (M J : EReal) := by
    have h := (hTgood ω hω.2).2 J
    exact (EReal.coe_toReal h.2.2 h.2.1).symm
  have hv : lagMin μ t L pr Ω b = (v : EReal) := by
    rw [lagMin, hM, hM, ← EReal.coe_add]
    dsimp only [v]
    rcases le_total (M .A) (M .B + b) with h | h
    · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  have hInf (J : Cls) (κ : OptionKind) (hκ : κ.IsExtAdmissible n) :
      ((M J - Emin : ℝ) : EReal) ≤
        ⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J Ω (auxField ω) i κ y w := by
    obtain ⟨u, m, hu, hm, hnear⟩ := hmin ω hω.1.1.1 i hi J κ hκ
    have heq : m = M J := EReal.coe_eq_coe_iff.mp (hm.symm.trans (hM J))
    rw [heq] at hnear
    rw [hu, EReal.coe_le_coe_iff]
    change |u - M J| ≤ Emin at hnear
    linarith only [(abs_le.mp hnear).1]
  have hfinite := (hTgood ω hω.2).1.2.1
  obtain ⟨hpl, hml⟩ := repair_lag_values_lower b Emin M
    (fun w => (hfinite (i + 1) (by omega) w).2) hInf
  obtain ⟨J, hwin⟩ : ∃ J : Cls, M J + repairLagCharge J b = v := by
    rcases le_total (M .A) (M .B + b) with h | h
    · exact ⟨.A, by simp only [repairLagCharge, add_zero, v, min_eq_left h]⟩
    · exact ⟨.B, by simp only [repairLagCharge, v, min_eq_right h]⟩
  obtain ⟨⟨F₀, hF₀, _⟩, _, _⟩ := (hTgood ω hω.2).2 J
  obtain ⟨W, hW⟩ := repair_fullWalk_as_option (d := d) (aux := auxField ω) hL hi F₀
  rw [hF₀.1, hM] at hW
  have hord : repairOrdinaryKind.IsExtAdmissible n := repair_ordinaryKind_admissible n
  have hMshare : levelMin μ t L pr J (repairOptionField L t d i repairOrdinaryKind Ω (auxField ω)) =
      (M J : EReal) := by rw [repair_optionField_ordinary, hM]
  have hnear : M J ≤ M J + (pr.q - deriv (slopeCost μ) t) *
      (boolShift d repairOrdinaryKind.dispCut + boolShift d repairOrdinaryKind.dispNext : ℤ) +
      ℓ ^ (0 : ℝ) * Q := by
    simp only [repairOrdinaryKind, boolShift, Bool.false_eq_true, ite_false, add_zero,
      Int.cast_zero,
      mul_zero, Real.rpow_zero, one_mul]
    exact le_add_of_nonneg_right hQ
  obtain ⟨hgeom, hcross⟩ := hgood ω hω.1.2
  obtain ⟨hpre, hmid, _, hmot⟩ := hgeom i hi J repairOrdinaryKind hord W (M J) (M J) hW hMshare
    hnear
  have hcnt y := h_continuation_eq_iInf_layeredWalk μ t L pr Ω (i + 1) (by omega) y
  have hy₂ : |(W.y₂ : ℝ)| ≤ H := hmid _ W.mid.end_mem_support
  have hnext : continuation μ t L pr Ω (i + 1)
      (W.y₂ - labelShift μ t L d pr Ω (i + 1) b W.y₂) ≤ continuation μ t L pr Ω (i + 1) W.y₂ +
        (Econt : EReal) := by
    unfold labelShift
    split
    · have hh : |((W.y₂ - (d : ℤ) : ℤ) : ℝ)| ≤ 2 * H := by
        rw [Int.cast_sub, Int.cast_natCast]
        have h := abs_sub_le (W.y₂ : ℝ) 0 (d : ℝ)
        simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at h
        linarith only [h, hy₂, hd]
      have ⟨a, c, ha, hcc, hac⟩ := hshift ω hω.1.1.2 i hi (W.y₂ - (d : ℤ)) hh
      change continuation μ t L pr Ω (i + 1) (W.y₂ - (d : ℤ) + (d : ℤ)) = (c : EReal) at hcc
      rw [sub_add_cancel] at hcc
      rw [ha, hcc, ← EReal.coe_add, EReal.coe_le_coe_iff]
      change |a - c| ≤ Econt at hac
      linarith only [le_of_abs_le hac]
    · rw [sub_zero]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))
  have hpu := repair_vPlus_upper b W hW
    (h_arrival_eq_iInf_layeredWalk μ t L pr J Ω (i + 1) W.y₂) (hcnt W.y₂) hnext
  rw [hwin] at hpu
  exact lagValues_near_lagMin_of_inputs_core_part1 h_continuation_eq_iInf_layeredWalk
    h_arrival_eq_iInf_layeredWalk μ h₀ Bmin Bcont B K ka kl ke km kc kr k hk t pr hk₁ hH₀ hQ hℓ h2
    hEA hAbsorb hEcont hEmin hE Gm Gc Gr hd T hTgood ω hω i hi b hM hv hpl hml J hwin W hW hord
    hcross hpre hmot hcnt hpu

/-- The lag-uniform comparison, pl:4253, conditional on the published inputs. -/
theorem lagValues_near_lagMin_of_inputs
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_continuation_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal))
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_intervalTests_of_intervalZ_le : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω)
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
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
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_optionMin_eq_iInf_optionValue : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (J : Cls) (ω aux : Config 1) (i : ℕ) (_hi : i < pr.m) (κ : OptionKind) (y w : ℤ)
    (_hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥),
    optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (W : OptionWalk L d pr.m i κ) (_ : W.y₁ = y ∧ W.y₂ = w), optionValue μ t L d pr J ω aux W)
    (h_marks_units : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ζ : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ tq : ℝ, deriv (slopeCost μ) tq = respTilt μ k t x →
        scaleR μ ((k : ℝ) ^ 19) t / scaleR μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) ∧
        (respShift μ k t : ℝ) / scaleW μ ((k : ℝ) ^ 20) t ≤
          C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) ∧
        c * ((k : ℝ) ^ 20) ^ (ζ / 10) * scaleR μ ((k : ℝ) ^ 20) t ≤
          scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ∧
        scaleR μ ((m * k ^ 19 : ℕ) : ℝ) tq ≤
          C * ((k : ℝ) ^ 20) ^ (ζ / 2) * scaleR μ ((k : ℝ) ^ 20) t ∧
        |respTilt μ k t x - deriv (slopeCost μ) t| * respShift μ k t ≤
          C * scaleR μ ((k : ℝ) ^ 19) t)
    (h_arrival_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
      (ω : Config 1) (c : ℕ) (y : ℤ),
      arrival μ t L pr J ω c y =
        ⨅ (y₀ : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
          (_ : IsLayeredWalk L 0 c π),
          arrival μ t L pr J ω 0 y₀ + ((kernelCost μ t ω π : ℝ) : EReal))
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
          |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤
            Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t :=
  lagValues_near_lagMin_of_inputs_core h_whole_holdsWOP h_continuation_eq_iInf_layeredWalk
    h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful h_scaleR_growth
    h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le h_kernelPrice_eq_tangentLine
    h_profileE_profileK_bounds_of_useful h_ae_levelMin_eq h_ae_existsUnique_isLexOptimal
    h_optionMin_eq_iInf_optionValue h_marks_units h_arrival_eq_iInf_layeredWalk F hU P hP μ hμ h₀
    hh₀ hh₀'

end FPPCurvature
