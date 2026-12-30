/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Events
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.OnEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.LayerEvents
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.LayerBounds
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Slope
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith

/-! CM-STRICT (m:strict, m:lag, m:cut) from the published probabilistic inputs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_tail_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G H : Set Ω} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (htG : P Gᶜ ≤ ENNReal.ofReal (a * r)) (htH : P Hᶜ ≤ ENNReal.ofReal (b * r)) :
    MeasurableSet (G ∩ H) ∧ P (G ∩ H)ᶜ ≤ ENNReal.ofReal ((a + b) * r) := by
  rw [add_mul]
  exact repair_measurableWitness_inter (mul_nonneg ha hr) (mul_nonneg hb hr) hG hH htG htH

/-- The statement assumed as `h_optionMin_near_levelMin` in `strict_labels_of_inputs`. -/
private abbrev OptionMinNearLevelMinInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) → ∃ v M : ℝ, (⨅ (y
      : ℤ) (w : ℤ), optionMin μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) i
      κ y w) = (v : EReal) ∧ levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) ∧ |v - M| ≤
      Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t

/-- The statement assumed as `h_lagValues_near_lagMin` in `strict_labels_of_inputs`. -/
private abbrev LagValuesNearLagMinInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ b : ℝ, ∃ vp vm v : ℝ, vPlus μ t (k ^ 19) (respShift μ k t) pr ω i b = (vp
      : EReal) ∧ vMinus μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b = (vm : EReal) ∧ lagMin μ
      t (k ^ 19) pr (primaryField ω) b = (v : EReal) ∧ |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' *
      scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^
      19) t

/-- The statement assumed as `h_optionWalk_repair` in `strict_labels_of_inputs`. -/
private abbrev OptionWalkRepairInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (_hB₁ : 0 < B₁), ∃ B' : ℝ, 0 < B' ∧
      ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
      |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m →
      pr.m < 2 * respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y
      : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y'
      ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G :
      Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
      ∀ ω ∈ G, ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) → ∀ W
      : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ, optionValue μ t (k ^ 19)
      (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v : EReal) → levelMin μ t (k ^ 19)
      pr J (primaryField ω) = (M : EReal) → v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k :
      ℝ) ^ 19) t → (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈
      W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤
      ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈ W.mid.support, |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ -
      boolShift (respShift μ k t) κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ)
      ^ 19) t) ∧ ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁) (cutSite (k ^ 19) (i + 1)
      (W.y₂ - boolShift (respShift μ k t) κ.dispNext)), IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
      arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ + ((kernelCost μ t (primaryField ω) W.pre
      + kernelCost μ t (primaryField ω) ρ + kernelCost μ t (primaryField ω) W.post - (pr.q - deriv
      (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤ ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k :
      ℝ) ^ 19) t : ℝ) : EReal)

/-- The statement assumed as `h_continuation_shift_near` in `strict_labels_of_inputs`. -/
private abbrev ContinuationShiftNearInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ, continuation μ t (k
      ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧ continuation μ t (k ^ 19) pr
      (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) = (c : EReal) ∧ |a - c| ≤ Real.log
      ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t

/-- The statement assumed as `h_intervalZ_tail_and_freq` in `strict_labels_of_inputs`. -/
private abbrev IntervalZTailAndFreqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε → (∃ C c κ : ℝ, 0 < C ∧ 0 < c
      ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ a b : ℤ, a < b → ((b - a) *
      (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h : ℝ, Measurable (intervalZ
      μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧ (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i
      < b ∧ InLayer ((k ^ 19)) i e) → ω e = ω' e) → intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω
      = intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧ ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal
      s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^
      κ))) ∧ ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → ∀ δ₀ D
      : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤
      5 / 4 → P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
      3 ∧ δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card < (((radiiExps (k ^ 20) ((k ^ 19))
      lam₁ lam₂).filter fun j => ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^
      19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19))
      ω).card : ℝ)} ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D))

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`strict_labels_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
      F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1
      / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → (∀ u : ℝ,
      0 < u → u ≤ u₀ → 0 < secondDiff μ t u ∧ c * secondDiff μ t u ≤ regTangent μ t (deriv
      (slopeCost μ) t) u ∧ regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧ c *
      secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧ regTangent μ t (deriv
      (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧ c * (u * (deriv (slopeCost μ) (t + u) - deriv
      (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ C * (u * (deriv (slopeCost
      μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧ (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ → c * (v /
      u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧ secondDiff μ t v ≤ C * (v / u) ^ p₁ *
      secondDiff μ t u) ∧ (∀ r s : ℝ, 1 ≤ r → r ≤ s → c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s
      t ∧ scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_ae_levelMin_eq` in `strict_labels_of_inputs`. -/
private abbrev AeLevelMinEqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x
      : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp
      J).Nonempty) → ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ, arrival μ t ((k ^
      19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧ (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
      continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧ (∀ (J
      : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω = ⨅ y : ℤ, arrival μ t ((k ^ 19))
      pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧ (∀ J : Cls, levelMin μ t ((k ^ 19)) pr
      J ω = ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω - pr.m * (k ^ 19 : ℕ) *
      dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))

/-- The statement assumed as `h_kernelPrice_eq_tangentLine` in `strict_labels_of_inputs`. -/
private abbrev KernelPriceEqTangentLineInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in `strict_labels_of_inputs`.
-/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 <
      C ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s → (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀
      → c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧ profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s
      t) ∧ (∀ y : ℝ, 0 ≤ profileK μ t s y ∧ profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ *
      scaleR μ s t)

/-- The statement assumed as `h_scaleR_growth` in `strict_labels_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K), ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t|
      ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s → c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The proof of `strict_labels_of_inputs`, stated with names for its long hypotheses. -/
private theorem strict_labels_of_inputs_core
    (h_optionMin_near_levelMin : OptionMinNearLevelMinInput)
    (h_lagValues_near_lagMin : LagValuesNearLagMinInput)
    (h_optionWalk_repair : OptionWalkRepairInput)
    (h_continuation_shift_near : ContinuationShiftNearInput)
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_kernelPrice_eq_tangentLine : KernelPriceEqTangentLineInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t|
      ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ /
      100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y
      ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈
      pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤
      (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y
      = 0) → ∃ G : Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^
      20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i : ℕ, i < pr.m → ∀ b : ℝ, (∀ y : ℤ, arrival μ t (k ^ 19) pr .A
      (primaryField ω) i y ≠ arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) → (∀ y
      : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠ arrival μ t (k ^ 19) pr .B
      (primaryField ω) (i + 1) y + (b : EReal)) → dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
      ω i b ≠ 0 → 1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal)
      ∧ |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧ |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
      Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ arrival μ t (k ^ 19) pr .A
      (primaryField ω) i z + continuation μ t (k ^ 19) pr (primaryField ω) i z ≤ levelMin μ t (k ^
      19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ)
      : EReal) ∧ arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) + continuation μ t (k ^ 19)
      pr (primaryField ω) i (z + 1) ≤ levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log
      ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧ ∀ (a a' : ℤ) (πA :
      (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z)) (πB : (latticeGraph
      1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))), IsLayeredWalk (k ^ 19) 0 i πA
      → IsLayeredWalk (k ^ 19) 0 i πB → arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
      ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) = arrival μ t (k ^ 19) pr .A
      (primaryField ω) i z → arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' + ((kernelCost μ t
      (primaryField ω) πB : ℝ) : EReal) = arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
      ∀ e ∈ πA.edges, e ∉ πB.edges := by
  obtain ⟨Bm, _, hmin⟩ := h_optionMin_near_levelMin F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Bv, hBv, hvals⟩ := h_lagValues_near_lagMin F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Bs, _, hshift⟩ := h_continuation_shift_near F hU P hP μ hμ h₀ hh₀ hh₀'
  let B₀ := max Bv Bs
  let B := B₀ + 2
  have hB₀ : 0 < B₀ := hBv.trans_le (le_max_left _ _)
  have hB : 0 < B := by dsimp [B]; linarith only [hB₀]
  obtain ⟨Br, hBr, hrepair⟩ := h_optionWalk_repair F hU P hP μ hμ h₀ hh₀ hh₀' B hB
  obtain ⟨Bc, _, hcontrol⟩ := h_optionWalk_repair F hU P hP μ hμ h₀ hh₀ hh₀' Br hBr
  let A₀ := max Br Bc
  let A := A₀ + 3
  have hA₀ : 0 < A₀ := hBr.trans_le (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hA₀]
  obtain ⟨γ, C₁, hγ, hC₁, hdecay⟩ :=
    scaleU_le_rpow_of_useful_of_inputs h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  have hdecay' : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C₁ * s ^ (-γ) :=
    fun t ht => (hdecay t (ht.trans (by norm_num))).2
  obtain ⟨p₀, p₁, c, C₂, u₀, hp₀, hp₁, _, hC₂, _, hK⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hK' : ∃ p C : ℝ, 0 ≤ p ∧ 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      ∀ y : ℝ, 0 ≤ profileK μ t s y ∧
        profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p * scaleR μ s t :=
    ⟨p₁, C₂, (zero_lt_one.trans hp₀).le.trans hp₁, hC₂.le,
      fun t ht s hs => (hK t (ht.trans (by norm_num)) s hs).2⟩
  have htests := repair_intervalTests_event_of_inputs h_intervalZ_tail_and_freq
    intervalTests_of_intervalZ_le F hU P hP μ hμ
  obtain ⟨Bk, _, hker⟩ := strict_layer_kernel_events F P hP μ A hA (h₀ / 100)
    (by linarith only [hh₀']) htests ⟨γ, C₁, hγ, hC₁, hdecay'⟩ hK'
    (fun t ht => h_kernelPrice_eq_tangentLine F hU P hP μ hμ t (ht.trans (by norm_num)))
  obtain ⟨kg, hgeom⟩ := strict_layer_radius_le_length_mul μ Br hγ hC₁ (by norm_num : (0 : ℝ) < 1)
    hdecay'
  obtain ⟨cg, hcg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨kw, hkw⟩ := repair_eventually_pow_nat (p := 19) (by decide)
    (repair_eventually_log_rpow_le 0 (by norm_num : (0 : ℝ) < 1 / 4) hcg)
  obtain ⟨kl, hkl⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ))
  obtain ⟨ka, hae⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  let Bf := max Bv (max Bm (max Br Bk))
  have hBf : 0 < Bf := hBv.trans_le (le_max_left _ _)
  refine ⟨Bf + 4, by linarith only [hBf], ?_⟩
  intro D hD
  obtain ⟨Cm, hCm, km, hmin⟩ := hmin D hD
  obtain ⟨Cv, hCv, kv, hvals⟩ := hvals D hD
  obtain ⟨Cs, hCs, ks, hshift⟩ := hshift D hD
  obtain ⟨Cr, hCr, kr, hrepair⟩ := hrepair D hD
  obtain ⟨Cc, hCc, kc, hcontrol⟩ := hcontrol D hD
  obtain ⟨Ck, hCk, kk, hker⟩ := hker D hD
  refine ⟨Cm + (Cv + (Cs + (Cr + (Cc + Ck)))), by positivity,
    max 2 (max kg (max kw (max kl (max ka (max km (max kv (max ks (max kr (max kc kk))))))))), ?_⟩
  intro k hk t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing hprice hzero
  simp only [max_le_iff] at hk
  rcases hk with ⟨hk₂, hkg, hkwk, hklk, hkak, hkm, hkv, hks, hkr, hkc, hkk⟩
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast ((by decide : 1 ≤ (2 : ℕ)).trans hk₂)
  let r := ((k : ℝ) ^ 20) ^ (-D)
  have hℓ := hkl k hklk
  have hLR : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk₁
  have hQ₁ : 1 ≤ scaleR μ ((k : ℝ) ^ 19) t := by
    have hh := hkw k hkwk
    rw [Real.rpow_zero] at hh
    exact hh.trans (hgrowth t ht 1 _ le_rfl hLR).2.2
  have hgeom' := hgeom k hkg t ht
  rw [one_mul] at hgeom'
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hm : 1 ≤ pr.m := hm₀.trans' (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨Gm, hGm, htGm, hgGm⟩ := hmin k hkm t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing
    hprice hzero
  obtain ⟨Gv, hGv, htGv, hgGv⟩ := hvals k hkv t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing
    hprice hzero
  obtain ⟨Gs, hGs, htGs, hgGs⟩ := hshift k hks t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing
    hprice hzero
  obtain ⟨Gr, hGr, htGr, hgGr⟩ := hrepair k hkr t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing
    hprice hzero
  obtain ⟨Gc, hGc, htGc, hgGc⟩ := hcontrol k hkc t ht x hx pr hq hm₀ hm₁ hgrp hgrpheight hspacing
    hprice hzero
  obtain ⟨Gk, hGk, htGk, hgGk⟩ := hker k hkk t ht pr.m hm₁
  have haes := (measurePreserving_primaryField F hP).quasiMeasurePreserving.ae
    (hae k hkak t ht x hx pr hq hm hgrp)
  obtain ⟨Ga, hGa, htGa, hgGa⟩ := repair_measurableWitness_of_ae haes
  obtain ⟨hcK, htcK⟩ := strict_tail_inter (P := sampleLaw F) (r := r) hr hCc.le hCk.le hGc hGk htGc
    htGk
  obtain ⟨hrcK, htrcK⟩ := strict_tail_inter (P := sampleLaw F) (r := r) hr hCr.le (add_nonneg
    hCc.le hCk.le) hGr hcK htGr htcK
  obtain ⟨hsrcK, htsrcK⟩ := strict_tail_inter (P := sampleLaw F) (r := r) (b := Cr + (Cc + Ck)) hr
    hCs.le (by positivity) hGs hrcK htGs htrcK
  obtain ⟨hvsrcK, htvsrcK⟩ := strict_tail_inter (P := sampleLaw F) (r := r) (b := Cs + (Cr + (Cc +
    Ck))) hr hCv.le (by positivity) hGv hsrcK htGv htsrcK
  obtain ⟨hmvsrcK, htmvsrcK⟩ := strict_tail_inter (P := sampleLaw F) (r := r) (b := Cv + (Cs + (Cr
    + (Cc + Ck)))) hr hCm.le (by positivity) hGm hvsrcK htGm htvsrcK
  have htail : sampleLaw F ((Gm ∩ (Gv ∩ (Gs ∩ (Gr ∩ (Gc ∩ Gk))))) ∩ Ga)ᶜ ≤
      ENNReal.ofReal ((Cm + (Cv + (Cs + (Cr + (Cc + Ck))))) * r) := by
    rw [compl_inter]
    exact (measure_union_le _ _).trans (by rw [htGa, add_zero]; exact htmvsrcK)
  refine ⟨_, hmvsrcK.inter hGa, htail, ?_⟩
  intro ω hω i hi b hstrict hstrict' hstar
  rcases hω with ⟨⟨hωm, hωv, hωs, hωr, hωc, hωk⟩, hωa⟩
  obtain ⟨hA, hH, hlevel, hlevelreal⟩ := hgGa ω hωa
  exact strict_labels_on_events μ k t pr ω Bm Bv Bs Br Bc Bk h₀ hBv hBr hk₂
    hℓ hQ₁ hgeom' hspacing (hgGm ω hωm) (hgGv ω hωv) (hgGs ω hωs) (hgGr ω hωr)
    (hgGc ω hωc) (hgGk ω hωk) hA hH hlevel (fun J => ⟨_, hlevelreal J⟩)
    i hi b hstrict hstrict' hstar

/-- m:strict and m:lag (pl:4269–4304), conditional on the published inputs. -/
theorem strict_labels_of_inputs
    (h_optionMin_near_levelMin : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) → ∃ v M : ℝ, (⨅ (y
      : ℤ) (w : ℤ), optionMin μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) i
      κ y w) = (v : EReal) ∧ levelMin μ t (k ^ 19) pr J (primaryField ω) = (M : EReal) ∧ |v - M| ≤
      Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t)
    (h_lagValues_near_lagMin : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ b : ℝ, ∃ vp vm v : ℝ, vPlus μ t (k ^ 19) (respShift μ k t) pr ω i b = (vp
      : EReal) ∧ vMinus μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b = (vm : EReal) ∧ lagMin μ
      t (k ^ 19) pr (primaryField ω) b = (v : EReal) ∧ |vp - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' *
      scaleR μ ((k : ℝ) ^ 19) t ∧ |vm - v| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^
      19) t)
    (h_optionWalk_repair : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₁ : ℝ) (_hB₁ : 0 < B₁), ∃ B' : ℝ, 0 < B' ∧
      ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
      |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m →
      pr.m < 2 * respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y
      : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y'
      ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G :
      Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
      ∀ ω ∈ G, ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) → ∀ W
      : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v M : ℝ, optionValue μ t (k ^ 19)
      (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v : EReal) → levelMin μ t (k ^ 19)
      pr J (primaryField ω) = (M : EReal) → v ≤ M + Real.log ((k : ℝ) ^ 20) ^ B₁ * scaleR μ ((k :
      ℝ) ^ 19) t → (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈
      W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤
      ((k : ℝ) ^ 20) ^ 2) ∧ (∀ z ∈ W.mid.support, |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ -
      boolShift (respShift μ k t) κ.dispCut))| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleW μ ((k : ℝ)
      ^ 19) t) ∧ ∃ ρ : (latticeGraph 1).Walk (cutSite (k ^ 19) i W.y₁) (cutSite (k ^ 19) (i + 1)
      (W.y₂ - boolShift (respShift μ k t) κ.dispNext)), IsLayeredWalk (k ^ 19) i (i + 1) ρ ∧
      arrival μ t (k ^ 19) pr J (primaryField ω) 0 W.y₀ + ((kernelCost μ t (primaryField ω) W.pre
      + kernelCost μ t (primaryField ω) ρ + kernelCost μ t (primaryField ω) W.post - (pr.q - deriv
      (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤ ((M + Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k :
      ℝ) ^ 19) t : ℝ) : EReal))
    (h_continuation_shift_near : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000), ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C :
      ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
      LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 *
      respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k
      : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
      ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈
      pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∃ G : Set RSample,
      MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i
      : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ, continuation μ t (k
      ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧ continuation μ t (k ^ 19) pr
      (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) = (c : EReal) ∧ |a - c| ≤ Real.log
      ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t)
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε → (∃ C c κ : ℝ, 0 < C ∧ 0 < c
      ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ a b : ℤ, a < b → ((b - a) *
      (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h : ℝ, Measurable (intervalZ
      μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧ (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i
      < b ∧ InLayer ((k ^ 19)) i e) → ω e = ω' e) → intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω
      = intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧ ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal
      s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^
      κ))) ∧ ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 → ∀ δ₀ D
      : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤
      5 / 4 → P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
      3 ∧ δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card < (((radiiExps (k ^ 20) ((k ^ 19))
      lam₁ lam₂).filter fun j => ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^
      19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19))
      ω).card : ℝ)} ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
      F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1
      / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → (∀ u : ℝ,
      0 < u → u ≤ u₀ → 0 < secondDiff μ t u ∧ c * secondDiff μ t u ≤ regTangent μ t (deriv
      (slopeCost μ) t) u ∧ regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧ c *
      secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧ regTangent μ t (deriv
      (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧ c * (u * (deriv (slopeCost μ) (t + u) - deriv
      (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ C * (u * (deriv (slopeCost
      μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧ (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ → c * (v /
      u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧ secondDiff μ t v ≤ C * (v / u) ^ p₁ *
      secondDiff μ t u) ∧ (∀ r s : ℝ, 1 ≤ r → r ≤ s → c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s
      t ∧ scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x
      : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp
      J).Nonempty) → ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ, arrival μ t ((k ^
      19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧ (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
      continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧ (∀ (J
      : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω = ⨅ y : ℤ, arrival μ t ((k ^ 19))
      pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧ (∀ J : Cls, levelMin μ t ((k ^ 19)) pr
      J ω = ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω - pr.m * (k ^ 19 : ℕ) *
      dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 <
      C ∧ 0 < u₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s → (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀
      → c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧ profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s
      t) ∧ (∀ y : ℝ, 0 ≤ profileK μ t s y ∧ profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ *
      scaleR μ s t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K), ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t|
      ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s → c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t|
      ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ /
      100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) → (∀ J, ∀ y
      ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) → (∀ y ∈
      pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤
      (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y
      = 0) → ∃ G : Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^
      20) ^ (-D)) ∧ ∀ ω ∈ G, ∀ i : ℕ, i < pr.m → ∀ b : ℝ, (∀ y : ℤ, arrival μ t (k ^ 19) pr .A
      (primaryField ω) i y ≠ arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) → (∀ y
      : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠ arrival μ t (k ^ 19) pr .B
      (primaryField ω) (i + 1) y + (b : EReal)) → dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
      ω i b ≠ 0 → 1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal)
      ∧ |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧ |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
      Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t ∧ arrival μ t (k ^ 19) pr .A
      (primaryField ω) i z + continuation μ t (k ^ 19) pr (primaryField ω) i z ≤ levelMin μ t (k ^
      19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ)
      : EReal) ∧ arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) + continuation μ t (k ^ 19)
      pr (primaryField ω) i (z + 1) ≤ levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log
      ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧ ∀ (a a' : ℤ) (πA :
      (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z)) (πB : (latticeGraph
      1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))), IsLayeredWalk (k ^ 19) 0 i πA
      → IsLayeredWalk (k ^ 19) 0 i πB → arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
      ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) = arrival μ t (k ^ 19) pr .A
      (primaryField ω) i z → arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' + ((kernelCost μ t
      (primaryField ω) πB : ℝ) : EReal) = arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
      ∀ e ∈ πA.edges, e ∉ πB.edges :=
  strict_labels_of_inputs_core h_optionMin_near_levelMin h_lagValues_near_lagMin
    h_optionWalk_repair h_continuation_shift_near h_intervalZ_tail_and_freq
    h_tangent_secondDiff_scaleR_powers_of_useful h_ae_levelMin_eq h_kernelPrice_eq_tangentLine
    h_profileE_profileK_bounds_of_useful h_scaleR_growth F hU P hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
