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
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Whole
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Events
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Crossing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.ContinuationPointwise
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Indices
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuation comparison at the layer displacement, pl:4258–4260. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private structure ContinuationComparisonInputs : Prop where
  h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
                ((q.val.1 ^ 19)) c π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}
  h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
  h_intervalTests_of_intervalZ_le : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω
  h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
  h_continuation_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal)
  h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z
  h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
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
  h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
  h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)
  h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t
  h_marks_units : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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

private abbrev ContinuationComparisonConclusion (F : Measure ℝ≥0) (μ : PtNorm 1)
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
        ∀ i : ℕ, i < pr.m → ∀ w : ℤ, |(w : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 → ∃ a c : ℝ,
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) w = (a : EReal) ∧
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) =
            (c : EReal) ∧
          |a - c| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t

private theorem continuation_log_controls (c W₀ Bg K Cu T₀ nCross : ℝ)
    (hB' : 0 < K + 1) :
    ∀ᶠ n : ℝ in atTop,
      1 ≤ Real.log n ∧ c⁻¹ ≤ Real.log n ∧
      W₀ * Real.log n ^ Bg ≤ Real.log n ^ (Bg + 1) ∧
      4 * Real.log n ^ K ≤ Real.log n ^ (K + 1) ∧ Cu ≤ Real.log n ^ (K + 1) ∧
      T₀ ^ 2 ≤ n ∧ nCross ≤ n := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 c⁻¹),
    repair_eventually_mul_log_rpow_le (A := Bg) (B := Bg + 1) (C := W₀) (by linarith),
    repair_eventually_mul_log_rpow_le (A := K) (B := K + 1) (C := 4) (by linarith),
    repair_eventually_mul_log_rpow_le (A := 0) (B := K + 1) (C := Cu) hB',
    eventually_ge_atTop (max (T₀ ^ 2) nCross)] with n hn hw h4 hu hnk
  rw [Real.rpow_zero, mul_one] at hu
  exact ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hw, h4, hu,
    (le_max_left _ _).trans hnk, (le_max_right _ _).trans hnk⟩

private theorem continuation_layer_scales {k : ℕ} (hk₂ : 2 ≤ k) :
    let n : ℕ := k ^ 20
    let L : ℕ := k ^ 19
    1 ≤ L ∧ (1 : ℝ) ≤ L ∧ (L : ℝ) ≤ n ∧ (1 : ℝ) ≤ n ∧ (3 : ℝ) ≤ n := by
  have hk₁ : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : (L : ℝ) ≤ n := by
    simp only [L, n, Nat.cast_pow]
    exact pow_le_pow_right₀ hkR (by decide)
  have hn : (1 : ℝ) ≤ n := hLR.trans hLn
  have hn₃ : (3 : ℝ) ≤ n := by
    have hh : (2 : ℝ) ^ 20 ≤ (k : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk₂) _
    simpa only [n, Nat.cast_pow] using (show (3 : ℝ) ≤ (k : ℝ) ^ 20 from
      (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 20).trans hh)
  exact ⟨hL, hLR, hLn, hn, hn₃⟩

private theorem continuation_shift_near_core (inputs : ContinuationComparisonInputs)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ContinuationComparisonConclusion F μ h₀ := by
  rcases inputs with ⟨h_whole_holdsWOP, h_intervalZ_tail_and_freq,
    h_intervalTests_of_intervalZ_le, h_ae_levelMin_eq, h_continuation_eq_iInf_layeredWalk,
    h_kernelPrice_eq_tangentLine, h_profileE_profileK_bounds_of_useful,
    h_respTilt_slope_scales_of_useful, h_scaleU_le_rpow_of_useful, h_scaleR_growth, h_marks_units⟩
  let ζ := h₀ / 100
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith
  obtain ⟨Cg, Bg, hCg, hBg, hWhole⟩ :=
    repair_whole_event_of_inputs h_whole_holdsWOP F hU P hP μ hμ 1 one_pos ζ hζ hζ'
  obtain ⟨c₁, uStar, Cε, B, _hc₁, huStar, hCε, _hB, hTests⟩ :=
    repair_intervalTests_event_of_inputs h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
      F hU P hP μ hμ
  obtain ⟨c, T, hc, hT, kTilt, hTilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨γ, T₀, hγ, hT₀, hSmall⟩ := h_scaleU_le_rpow_of_useful F hU P hP μ hμ
  obtain ⟨cg, hcg, hGrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨_, Cu, _, hCu, ku, hUnits⟩ := h_marks_units F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨ka, hAttain⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨p₀, p, _, Ck, _, hp₀, hp, _, hCk, _, hProfile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  let A := Bg + 1
  let W₀ := Cg * T ^ 2 + T + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨kr, hRadius⟩ := repair_crossing_shape_eventually μ hT₀ hγ huStar (A := A)
    (fun t ht s hs => (hSmall t (ht.trans (by norm_num))).2 s hs)
  obtain ⟨K, hK, nCross, hCross⟩ := repair_crossing_polylog μ hA hCε
    ((zero_lt_one.trans hp₀).le.trans hp) hCk
    (fun t ht s hs => (hProfile t (ht.trans (by norm_num)) s hs).2)
  let B' := K + 1
  have hB' : 0 < B' := by dsimp [B']; linarith
  have hlogs := continuation_log_controls c W₀ Bg K Cu T₀ nCross hB'
  obtain ⟨kl, hLog⟩ := repair_eventually_pow_nat (p := 20) (by decide) hlogs
  refine ⟨B', hB', ?_⟩
  intro D hD
  obtain ⟨Cwhole, hCwhole, hg⟩ := hWhole D 0 1 hD le_rfl one_pos
  obtain ⟨Ctest, hCtest, kt, htst⟩ := hTests D 3 14 hD (by norm_num) (by norm_num)
  refine ⟨Cwhole + Ctest, by positivity, max 2 (max kTilt (max ku (max ka (max kr (max kl kt))))),
    ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp _hheights _hsep _hprices _hzero
  have hk₂ : 2 ≤ k := by omega
  have hk₁ : 1 ≤ k := by omega
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  let Q := scaleR μ ((k : ℝ) ^ 19) t
  let M := ℓ ^ K * Q
  obtain ⟨hL, hLR, hLn, hn, hn₃⟩ := continuation_layer_scales hk₂
  have ⟨hℓ, hcℓ, hwℓ, h4ℓ, huℓ, hT₀n, hCrossn⟩ := hLog k (by omega)
  change 1 ≤ ℓ at hℓ
  change c⁻¹ ≤ ℓ at hcℓ
  have hQ : 0 < Q := by
    have qpos := (hGrowth t (ht.trans (by norm_num)) (L : ℝ) (L : ℝ) hLR le_rfl).2.2
    exact (mul_pos hcg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hLR) _)).trans_le
      (by simpa only [L, Nat.cast_pow] using qpos)
  have hmpos : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ ζ).trans hm
  obtain ⟨tq, htq, _, hdiff, htqChart, hComp, _⟩ := hTilt k (by omega) t ht x hx
  have hq' := hq.trans htq.symm
  have hδ := (hUnits k (by omega) t ht pr.m hm hm' x hx tq htq).2.2.2.2
  rw [← hq] at hδ
  have hR₀ := hGrowth t (ht.trans (by norm_num)) (L : ℝ) (n : ℝ) hLR hLn
  have hUn : scaleU μ n t * (L : ℝ) ≤ scaleW μ L t :=
    repair_layer_scaleU_le (zero_lt_one.trans_le hLR) (zero_lt_one.trans_le hn)
      (Real.sSup_nonneg fun _ hr => hr.1.le) hR₀.2.1
  have hdiff' : |tq - t| * (L : ℝ) ≤ T * scaleW μ L t := by
    have hd' : |tq - t| ≤ T * scaleU μ n t := by simpa only [n, Nat.cast_pow] using hdiff
    calc
      _ ≤ (T * scaleU μ n t) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg L)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUn hT.le
  have hComp' := hComp (L : ℝ) hLR (by simpa only [L, n, Nat.cast_pow] using hLn)
  have hWtq : scaleW μ L tq ≤ T ^ 2 * scaleW μ L t := by
    unfold scaleW
    rw [← mul_pow]
    exact pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hLR) tq).1.le
      hComp'.2 2
  have hslack : Q ≤ ℓ * scaleR μ L tq := by
    have hinv := (inv_le_iff_one_le_mul₀ hc).mp hcℓ
    have hQ' : 0 ≤ scaleR μ L t :=
      (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hLR) t).1.le
    calc
      Q = scaleR μ L t := by simp only [Q, L, Nat.cast_pow]
      _ ≤ (c * ℓ) * scaleR μ L t := le_mul_of_one_le_left hQ' (by rwa [mul_comm])
      _ ≤ ℓ * scaleR μ L tq := by
        rw [mul_comm c ℓ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hComp'.1 (zero_le_one.trans hℓ)
  have hWlin : scaleW μ L t ≤ T₀ ^ 2 * (L : ℝ) := by
    have hh := (hGrowth t (ht.trans (by norm_num)) 1 (L : ℝ) le_rfl hLR).2.1
    rw [div_one] at hh
    exact repair_scaleW_upper_linear (Nat.cast_nonneg L) (Real.sSup_nonneg fun _ hr => hr.1.le)
      (hh.trans (mul_le_mul_of_nonneg_left (hSmall t (ht.trans (by norm_num))).1 (by positivity)))
  have hd : (d : ℝ) ≤ scaleW μ L t := by
    simpa only [d, L, Nat.cast_pow] using repair_respShift_le μ k t
  have hdn : (d : ℝ) ≤ (n : ℝ) ^ 2 := calc
    _ ≤ T₀ ^ 2 * (L : ℝ) := hd.trans hWlin
    _ ≤ (n : ℝ) * n := mul_le_mul (by simpa only [n, Nat.cast_pow] using hT₀n) hLn
      (Nat.cast_nonneg L) (Nat.cast_nonneg n)
    _ = _ := by ring
  let S := (Finset.range pr.m) ×ˢ repairHeights (3 * n ^ 2)
  have hScard : (S.card : ℝ) ≤ 14 * ((k : ℝ) ^ 20) ^ (3 : ℝ) := by
    have hmN : pr.m ≤ 2 * n := hm'.le.trans (Nat.mul_le_mul_left _
      (repair_respLayers_le hk₁ hζ'.le))
    have hmR : (pr.m : ℝ) ≤ 2 * n := by exact_mod_cast hmN
    simp only [S, Finset.card_product, Finset.card_range, repair_card_heights, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2 * (3 * (n : ℝ) ^ 2) + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ (n : ℝ) ^ 2 from one_le_pow₀ hn)
      (show 0 ≤ 2 * (n : ℝ) by positivity)
    have hnEq : (k : ℝ) ^ 20 = (n : ℝ) := by simp only [n, Nat.cast_pow]
    rw [hnEq, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ _]
    linarith only [hh, h2]
  have hprimary := measurePreserving_primaryField F hP
  obtain ⟨G, hG, hGtail, hGwhole⟩ := hg k hk₂ tq htqChart (Finset.univ : Finset Unit)
    (by simp) (fun _ => primaryField) (fun _ _ => hprimary)
  obtain ⟨Tst, hTst, hTtail, hTtest⟩ := htst k (by omega) t ht S hScard
    (fun j => j.1) (fun j => j.2) (fun _ => primaryField) (fun _ _ => hprimary)
  have hae := hprimary.quasiMeasurePreserving.ae (hAttain k (by omega) t ht x hx pr hq hmpos hgrp)
  obtain ⟨H, hH, hHtail, hHfin⟩ := repair_measurableWitness_of_ae hae
  let rC := ((k : ℝ) ^ 20) ^ (-D)
  obtain ⟨hGT, hGTtail⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Cwhole * rC) (by positivity : 0 ≤ Ctest * rC) hG hTst hGtail hTtail
  obtain ⟨hFin, hFinTail⟩ := repair_measurableWitness_inter
    (by positivity : 0 ≤ Cwhole * rC + Ctest * rC) le_rfl hGT hH
    hGTtail (by rw [hHtail, ENNReal.ofReal_zero])
  refine ⟨(G ∩ Tst) ∩ H, hFin, ?_, ?_⟩
  · rw [add_mul]
    simpa only [add_zero, rC] using hFinTail
  intro ω hω i hi w hw
  let c₀ := i + 1
  let Ω := primaryField ω
  have hc₀ : c₀ ≤ pr.m := by omega
  have hfinite := (hHfin ω hω.2).2.1 c₀ hc₀
  have hQM : Q ≤ M := le_mul_of_one_le_left hQ.le (Real.one_le_rpow hℓ (by linarith))
  have hBnd : 2 * M + 2 * Q ≤ ℓ ^ B' * Q := by
    have hh := mul_le_mul_of_nonneg_right h4ℓ hQ.le
    change 4 * ℓ ^ K * Q ≤ ℓ ^ B' * Q at hh
    dsimp only [M]
    linarith only [hQM, hh]
  have hwidth := repair_width_comparison (W := scaleW μ L t) (B := Cg)
    (a := ℓ ^ Bg) (sq_nonneg _) hT.le (Real.one_le_rpow hℓ hBg.le) hdiff' hWtq hCg.le
  have hwide := hwidth.trans (mul_le_mul_of_nonneg_right hwℓ (sq_nonneg (scaleR μ L t)))
  have hbcap (u : ℤ) (hu : u = w ∨ u = w + d) : |(u : ℝ)| ≤ (3 * n ^ 2 : ℕ) := by
    have hw' : |(w : ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by simpa only [n, Nat.cast_pow] using hw
    push_cast
    rcases hu with rfl | rfl
    · linarith only [hw', sq_nonneg (n : ℝ)]
    · rw [Int.cast_add, Int.cast_natCast]
      have hd' : |(d : ℝ)| ≤ (n : ℝ) ^ 2 := by rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      exact (abs_add_le _ _).trans ((add_le_add hw' hd').trans (by ring_nf; rfl))
  refine repair_continuation_pointwise (c := c₀) (L := L) (d := d) (y := w) (tq := tq)
    (ω := Ω) (T := ℓ ^ B' * Q) hL hc₀ hq' hQ hBnd
    (hδ.trans (mul_le_mul_of_nonneg_right huℓ hQ.le)) hwide hd hfinite
    (fun u => h_continuation_eq_iInf_layeredWalk μ t L pr Ω c₀ hc₀ u) ?_ ?_
  · intro hc u hu v π hπ hp z hz hz₁ hz₂
    have hyN : |(u : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 := by
      have hh := mul_le_mul_of_nonneg_right hn₃ (show 0 ≤ (n : ℝ) ^ 2 by positivity)
      have h := hbcap u hu
      simp only [n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h hh
      exact h.trans (hh.trans_eq (by ring))
    have hlimit : (pr.m : ℤ) ≤ 2 * (respLayers ζ k : ℤ) := by exact_mod_cast hm'.le
    have hslack' : Q ≤ Real.log ((k : ℝ) ^ 20) ^ (1 : ℝ) * scaleR μ ((k : ℝ) ^ 19) tq := by
      simpa only [ℓ, L, Nat.cast_pow, Real.rpow_one] using hslack
    have hg' := (hGwhole ω hω.1.1 () (Finset.mem_univ ()) c₀ pr.m (Int.natCast_nonneg _)
      (by omega) hlimit u hyN v π hπ
      (fun v' π' hπ' => (hp v' π' hπ').trans (add_le_add_right hslack' _))).1 c₀
      le_rfl (by omega) z hz hz₁ hz₂
    simpa only [ℓ, L, Nat.cast_pow] using hg'
  · intro hc u hu v hv
    have hmem : (c₀, u) ∈ S := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, repair_mem_heights.mpr (hbcap u hu)⟩
    have hshape : |(v : ℝ) - u - t * L| ≤ uStar * L :=
      hv.trans (by simpa only [ℓ, L, Nat.cast_pow] using hRadius k (by omega) t ht)
    have htested : IntervalTests μ t ((u : ℝ) - t * ((c₀ : ℤ) * L)) L
        c₀ ((c₀ : ℤ) + 1) c₁ uStar (1 / 2) Cε (ℓ ^ B) Ω := by
      simpa only [ℓ, L, Ω, Nat.cast_pow] using hTtest ω hω.1.2 (c₀, u) hmem
    have hprice := h_kernelPrice_eq_tangentLine F hU P hP μ hμ t
      (ht.trans (by norm_num)) (vtx L (v - u))
    have hh := hCross ((k : ℝ) ^ 20) hCrossn L hL t ht c₀ u v Ω c₁ uStar htested
      hshape hv hprice
    simpa only [Q, M, L, Nat.cast_pow] using hh

/-- Continuation comparison using the independently stated probabilistic and scale inputs. -/
theorem continuation_shift_near_of_inputs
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
                ((q.val.1 ^ 19)) c π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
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
    (h_continuation_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal))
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
          continuation μ t (k ^ 19) pr (primaryField ω) (i + 1) (w + ((respShift μ k t) : ℤ)) =
            (c : EReal) ∧
          |a - c| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t := by
  exact continuation_shift_near_core
    ⟨h_whole_holdsWOP, h_intervalZ_tail_and_freq,
      h_intervalTests_of_intervalZ_le, h_ae_levelMin_eq, h_continuation_eq_iInf_layeredWalk,
      h_kernelPrice_eq_tangentLine, h_profileE_profileK_bounds_of_useful,
      h_respTilt_slope_scales_of_useful, h_scaleU_le_rpow_of_useful, h_scaleR_growth, h_marks_units⟩
    F hU P hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
