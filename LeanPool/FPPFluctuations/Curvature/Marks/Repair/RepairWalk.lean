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
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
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

/-- The statement assumed as `h_whole_holdsWOP` in `optionWalk_repair_of_inputs`. -/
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
`optionWalk_repair_of_inputs`. -/
private abbrev ContinuationEqIInfLayeredWalkInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal)

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in `optionWalk_repair_of_inputs`.
-/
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

/-- The statement assumed as `h_scaleU_le_rpow_of_useful` in `optionWalk_repair_of_inputs`. -/
private abbrev ScaleULeRpowOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)

/-- The statement assumed as `h_scaleR_growth` in `optionWalk_repair_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_intervalZ_tail_and_freq` in `optionWalk_repair_of_inputs`. -/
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

/-- The statement assumed as `h_intervalTests_of_intervalZ_le` in `optionWalk_repair_of_inputs`.
-/
private abbrev IntervalTestsOfIntervalZLeInput : Prop :=
    ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω

/-- The statement assumed as `h_kernelPrice_eq_tangentLine` in `optionWalk_repair_of_inputs`. -/
private abbrev KernelPriceEqTangentLineInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`optionWalk_repair_of_inputs`. -/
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

/-- The statement assumed as `h_ae_levelMin_eq` in `optionWalk_repair_of_inputs`. -/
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

/-- The statement assumed as `h_ae_existsUnique_isLexOptimal` in `optionWalk_repair_of_inputs`. -/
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

/-- The statement assumed as `h_optionMin_eq_iInf_optionValue` in `optionWalk_repair_of_inputs`.
-/
private abbrev OptionMinEqIInfOptionValueInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (J : Cls) (ω aux : Config 1) (i : ℕ) (_hi : i < pr.m) (κ : OptionKind) (y w : ℤ)
    (_hH : continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext) ≠ ⊥),
    optionMin μ t L d pr J ω aux i κ y w =
      ⨅ (W : OptionWalk L d pr.m i κ) (_ : W.y₁ = y ∧ W.y₂ = w), optionValue μ t L d pr J ω aux W

/-- The conclusion of `optionWalk_repair_of_inputs`. -/
private abbrev OptionWalkRepairOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
    (h₀ : ℝ) (B₁ : ℝ) : Prop :=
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
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal)

/-- The proof of `optionWalk_repair_of_inputs`, stated with names for its long hypotheses and its
conclusion. -/
private theorem optionWalk_repair_of_inputs_core (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_continuation_eq_iInf_layeredWalk : ContinuationEqIInfLayeredWalkInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleU_le_rpow_of_useful : ScaleULeRpowOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_intervalTests_of_intervalZ_le : IntervalTestsOfIntervalZLeInput)
    (h_kernelPrice_eq_tangentLine : KernelPriceEqTangentLineInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_optionMin_eq_iInf_optionValue : OptionMinEqIInfOptionValueInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (hB₁ : 0 < B₁) :
    OptionWalkRepairOfInputsConclusion F μ h₀ B₁ := by
  unfold OptionWalkRepairOfInputsConclusion
  obtain ⟨Bmin, hBmin, hMin⟩ := optionMin_near_levelMin_of_inputs h_whole_holdsWOP
    h_continuation_eq_iInf_layeredWalk h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful
    h_scaleR_growth h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
    h_kernelPrice_eq_tangentLine h_profileE_profileK_bounds_of_useful h_ae_levelMin_eq
    h_ae_existsUnique_isLexOptimal h_optionMin_eq_iInf_optionValue F hU P hP μ hμ h₀ hh₀ hh₀'
  let U := max B₁ Bmin + 1
  have hU₀ : 0 ≤ U := by dsimp [U]; linarith only [hB₁, le_max_left B₁ Bmin]
  obtain ⟨B, K, hB, hK, hEvents⟩ := repair_option_events_of_inputs h_whole_holdsWOP
    h_continuation_eq_iInf_layeredWalk h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful
    h_scaleR_growth h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
    h_kernelPrice_eq_tangentLine h_profileE_profileK_bounds_of_useful F hU P hP μ hμ h₀ hh₀ hh₀' U
      hU₀
  obtain ⟨ka, hAttain⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  let B' := max B (max B₁ K) + 1
  have hB' : 0 < B' := by dsimp [B']; linarith only [hB, le_max_left B (max B₁ K)]
  have hlogs : ∀ᶠ n : ℝ in atTop,
      1 ≤ Real.log n ∧ 2 * Real.log n ^ max B₁ Bmin ≤ Real.log n ^ U ∧
        4 * Real.log n ^ max B₁ K ≤ Real.log n ^ B' := by
    exact (Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((repair_eventually_mul_log_rpow_le (A := max B₁ Bmin) (B := U) (C := 2)
        (by dsimp [U]; linarith)).and
      (repair_eventually_mul_log_rpow_le (A := max B₁ K) (B := B') (C := 4)
        (by dsimp [B']; linarith only [le_max_right B (max B₁ K)])))
  obtain ⟨ke, hLog⟩ := repair_eventually_pow_nat (p := 20) (by decide) hlogs
  refine ⟨B', hB', fun D hD => ?_⟩
  obtain ⟨Cm, hCm, km, hg⟩ := hMin D hD
  obtain ⟨Cr, hCr, kr, hr⟩ := hEvents D hD
  refine ⟨Cm + Cr, by positivity, max 1 (max ka (max km (max kr ke))), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hheights hsep hprices hzero
  have hk₁ : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  let Q := scaleR μ ((k : ℝ) ^ 19) t
  let E := ℓ ^ K * Q
  let H := ((k : ℝ) ^ 20) ^ 2
  let R := ℓ ^ B * scaleW μ ((k : ℝ) ^ 19) t
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hQ : 0 < Q := by
    have hh := scaleW_pos μ (pow_pos hkR 19) t
    have hnon : 0 ≤ Q := Real.sSup_nonneg fun _ h => h.1.le
    exact hnon.lt_of_ne (by intro h; exact (ne_of_gt hh) (by change Q ^ 2 = 0; rw [← h,
      zero_pow (by decide)]))
  have hmpos : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ _).trans hm
  obtain ⟨hℓ, h2, h4⟩ := hLog k (by omega)
  obtain ⟨G, hG, hGtail, hmin⟩ := hg k (by omega) t ht x hx pr hq hm hm' hgrp hheights hsep hprices
    hzero
  obtain ⟨H₁, hH, hHtail, _, hgood⟩ := hr k (by omega) t ht x hx pr hq hm hm' hheights
  let S := repairOptionIndices n pr.m
  let field (j : ℕ × OptionKind) (ω : RSample) :=
    repairOptionField L t d j.1 j.2 (primaryField ω) (auxField ω)
  have hA := hAttain k (by omega) t ht x hx pr hq hmpos hgrp
  have hae : ∀ᵐ ω ∂sampleLaw F, ∀ j : S,
      (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
        continuation μ t L pr (field j ω) i y ≠ ⊥ ∧ continuation μ t L pr (field j ω) i y ≠ ⊤) ∧
      (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t L pr J (field j ω) =
        ⨅ y : ℤ, arrival μ t L pr J (field j ω) i y + continuation μ t L pr (field j ω) i y) := by
    apply ae_all_iff.mpr
    intro j
    have hj := (repair_measurePreserving_optionField hP L t d j.val.1
      j.val.2).quasiMeasurePreserving.ae hA
    exact hj.mono (fun ω hw => ⟨hw.2.1, hw.2.2.1⟩)
  obtain ⟨T, hT, hnull, hTgood⟩ := repair_measurableWitness_of_ae hae
  let rC := ((k : ℝ) ^ 20) ^ (-D)
  obtain ⟨hGH, hGHtail⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Cm * rC) (by positivity : 0 ≤ Cr * rC) hG hH hGtail hHtail
  obtain ⟨hGT, hGTtail⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Cm * rC + Cr * rC) le_rfl hGH hT hGHtail
    (by rw [hnull, ENNReal.ofReal_zero])
  refine ⟨(G ∩ H₁) ∩ T, hGT, by simpa only [add_zero, add_mul, rC] using hGTtail, ?_⟩
  intro ω hω i hi J κ hκ W v M hv hM hnear
  obtain ⟨vmin, M₀, hvmin, hM₀, hnearMin⟩ := hmin ω hω.1.1 i hi J κ hκ
  have hMM : M₀ = M := EReal.coe_eq_coe_iff.mp (hM₀.symm.trans hM)
  rw [hMM] at hnearMin
  have hF := hTgood ω hω.2 ⟨(i, κ), repair_mem_optionIndices hi hκ⟩
  let Ω := field (i, κ) ω
  let δ := pr.q - deriv (slopeCost μ) t
  let s := ((boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)
  let m := vmin - δ * s
  have harray := repair_iInf_optionMin_eq_levelMin μ t L d hL pr J (primaryField ω) (auxField ω)
    i hi κ (hF.2 J i (by omega)) (fun y => (hF.1 i (by omega) y).1)
  have hmΩ : levelMin μ t L pr J Ω = (m : EReal) := by
    have hh : levelMin μ t L pr J Ω + ((δ * s : ℝ) : EReal) = (vmin : EReal) :=
      harray.symm.trans hvmin
    calc
      _ = (levelMin μ t L pr J Ω + ((δ * s : ℝ) : EReal)) - ((δ * s : ℝ) : EReal) :=
        EReal.add_sub_cancel_right.symm
      _ = _ := by rw [hh, ← EReal.coe_sub]
  have hgain : ℓ ^ B₁ * Q + ℓ ^ Bmin * Q ≤ ℓ ^ U * Q := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left B₁
      Bmin)) hQ.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right B₁
      Bmin)) hQ.le
    have hh := mul_le_mul_of_nonneg_right h2 hQ.le
    change 2 * ℓ ^ max B₁ Bmin * Q ≤ ℓ ^ U * Q at hh
    linarith only [h₁, h₂, hh]
  have hn : v ≤ m + δ * s + ℓ ^ U * Q := by
    have h := (abs_le.mp hnearMin).1
    dsimp only [m]
    linarith only [hnear, h, hgain]
  have ⟨hgeom, hcross⟩ := hgood ω hω.1.2
  obtain ⟨hpre, hmid, hpost, hmot⟩ := hgeom i hi J κ hκ W v m hv hmΩ hn
  have hmotion : ∀ z ∈ W.mid.support,
      |lineOffset t 0 (z - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R - d := by
    intro z hz
    exact le_sub_iff_add_le.mpr (hmot z hz)
  obtain ⟨hy, hy', hw, hw'⟩ := repair_middle_endpoints hκ W hpre hmid hmotion
  have hH₀ : 0 ≤ H := by positivity
  have hw₀ : |(W.y₂ : ℝ) - (W.y₁ - boolShift d κ.dispCut : ℤ) - t * L| ≤ R :=
    hw.trans (sub_le_self _ (Nat.cast_nonneg d))
  have hw₁ : |((W.y₂ - boolShift d κ.dispNext : ℤ) : ℝ) - W.y₁ - t * L| ≤ R := by
    simpa only [d, L, sub_add_cancel] using hw'
  have hl := (hcross i hi κ hκ _ _ (hy'.trans (by linarith only [hH₀]))
    (by simpa only [L, Nat.cast_pow] using hw₀)).1
  have hh := (hcross i hi repairOrdinaryKind (repair_ordinaryKind_admissible n) _ _
    (hy.trans (by linarith only [hH₀])) (by simpa only [L, Nat.cast_pow] using hw₁)).2
  rw [repair_ordinaryKind_field] at hh
  obtain ⟨ρ, hρ, hρval⟩ := repair_replace_middle hv hQ hl hh
  have hR : R ≤ ℓ ^ B' * scaleW μ ((k : ℝ) ^ 19) t := by
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ
      (by dsimp [B']; linarith only [le_max_left B (max B₁ K)])) (sq_nonneg _)
  have hprice : v + 2 * E + Q ≤ M + ℓ ^ B' * Q := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left B₁ K))
      hQ.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right B₁ K))
      hQ.le
    have hk₀ : 0 ≤ max B₁ K := by linarith only [hB₁, le_max_left B₁ K]
    have h₃ := le_mul_of_one_le_left hQ.le (Real.one_le_rpow hℓ hk₀)
    have h₄ := mul_le_mul_of_nonneg_right h4 hQ.le
    change 4 * ℓ ^ max B₁ K * Q ≤ ℓ ^ B' * Q at h₄
    dsimp only [E]
    linarith only [hnear, h₁, h₂, h₃, h₄]
  exact ⟨hpre, hmid, hpost, (fun z hz => (le_sub_iff_add_le.mpr (hmot z hz)).trans
    ((sub_le_self _ (Nat.cast_nonneg d)).trans hR)), ρ, hρ, hρval.trans (EReal.coe_le_coe_iff.mpr
      hprice)⟩

/-- The repair clause of m:optional (pl:4251–4252), conditional on the published inputs. -/
theorem optionWalk_repair_of_inputs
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
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) →
          v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ) ^ 19) t) ∧
          ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁)
              (cutSite (k ^ 19) (i + 1) (W.y₂ - boolShift (respShift μ k t) κ.dispNext)),
            IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
            arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ +
                ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) ρ +
                  kernelCost μ t (primaryField ω) W.post -
                  (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
              ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) :=
  optionWalk_repair_of_inputs_core h_whole_holdsWOP h_continuation_eq_iInf_layeredWalk
    h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful h_scaleR_growth
    h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le h_kernelPrice_eq_tangentLine
    h_profileE_profileK_bounds_of_useful h_ae_levelMin_eq h_ae_existsUnique_isLexOptimal
    h_optionMin_eq_iInf_optionValue F hU P hP μ hμ h₀ hh₀ hh₀' B₁ hB₁

end FPPCurvature
