/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Field
import LeanPool.FPPFluctuations.Curvature.Approach.Total.FixedScale
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Radii
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Rare
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Schedule
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Encounter moments and the restriction to rare events (pl:4028–4100). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

section


variable
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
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
    (h_layerEnds_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)})
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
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
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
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
    (h_center_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
        (∀ c : ℤ, sStar ≤ (σ * (c - i') * (k ^ 19) : ℝ) → (σ * (c - i') * (k ^ 19) : ℝ) ≤
          2 * sStar →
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
              C * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ)))
    (h_approach_moment_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, 1 ≤ Dstar → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ k₀ ρ₀ : ℕ, ∃ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
      (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      (∀ κ y : ℤ, ENNReal.ofReal (1 - ε) ≤ P (G k t ρ κ y)) ∧
      ∀ (i₀ i₁ : ℤ) (Z : Finset (ℤ × ℤ)),
        (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
        (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) ∧
            ((z.1 * (k ^ 19 : ℕ) : ℤ) : ℝ) < a + ((ρ * k ^ 19 : ℕ) : ℝ) ∧
            c ≤ lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) ∧
            lineOffset t 0 (cutSite (k ^ 19) z.1 z.2) < c + scaleW μ (ρ * k ^ 19 : ℕ) t).card ≤
          Dstar) →
        ∀ (x : Config 1) (f g : Fin 2 → ℤ → EReal),
        (∀ J, ∀ᵐ ξ ∂Measure.infinitePi (fun _ : Edge 1 => F),
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊤ ∧
          layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
              (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ) ≠ ⊥) →
        ∫⁻ ξ, (∑ z ∈ Z, (approachEvent μ t (k ^ 19) i₀ i₁ f g ρ C₀ z.1 z.2 ∩ G k t ρ z.1
          z.2).indicator
            (fun _ => (1 : ℝ≥0∞))
            (refill (⋃ z ∈ Z, approachBoxEdges μ t (k ^ 19) ρ z.1 z.2) x ξ)) ^ j
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C)

include h_scaleR_growth h_intervalZ_tail_and_freq h_layerEnds_holdsWOP
  h_compact_and_short_of_shellZ_le h_center_of_shellZ_le h_approach_moment_of_useful

open Classical in
/-- The encounter moment bound (o:total, pl:4028–4031), from the published inputs. -/
theorem encounterSet_moment_le_of_useful_of_inputs (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁' : lam₁ < 1
      / 20)
    (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) :
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∫⁻ ω, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ^ j ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ ε) := by
  classical
  intro j hj ε hε
  let β := min ((1 / 20 - lam₁) / 8) (ε / (16 * (j : ℝ)))
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  have hβ : 0 < β := lt_min (by linarith only [hlam₁']) (div_pos hε (by positivity))
  let l₁ := 1 / 20 - 2 * β
  let l₂ := 1 / 20 - β
  have hll : lam₁ < l₁ := by
    have := min_le_left ((1 / 20 - lam₁) / 8) (ε / (16 * (j : ℝ)))
    dsimp only [l₁, β]
    linarith only [this, hlam₁']
  have hl₁ : 0 < l₁ := hlam₁.trans hll
  have hl₁₂ : l₁ < l₂ := by dsimp only [l₁,l₂]; linarith only [hβ]
  have hl₂ : l₂ < 1 / 20 := by dsimp only [l₂]; linarith only [hβ]
  have hβ' : 2 * β < 1 / 20 := by dsimp only [l₁] at hl₁; linarith only [hl₁]
  let D := 6 * (j : ℝ)
  have hD : 0 < D := by positivity
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨a, ha, kR, hR⟩ := encounter_fine_radii_card β hβ hβ'
  obtain ⟨Cp, Bp, hCp, hBp, hEnds⟩ := h_layerEnds_holdsWOP F hU P hP μ hμ
  obtain ⟨CE, hCE, hEbad⟩ := hEnds D hD
  obtain ⟨K, hK, kSc, hSc⟩ := encounter_fine_comparisons μ hc hg hβ hβ' A₀ Cp Bp hCp
  obtain ⟨c₁, uStar, hc₁, hu, hu', hFreq⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨ε₀, hε₀, hfield⟩ := encounter_shifted_approach_of_inputs h_compact_and_short_of_shellZ_le
    h_center_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ hu hu'
  let ε' := min ε₀ 1 / 2
  have hε' : 0 < ε' := by positivity
  have hε'₀ : ε' < ε₀ := by
    have := min_le_left ε₀ (1 : ℝ)
    dsimp only [ε']
    linarith only [hε₀, this]
  have hε'₁ : ε' < 1 := by
    have := min_le_right ε₀ (1 : ℝ)
    dsimp only [ε']
    linarith only [this]
  obtain ⟨Cε₀, hCε₀, hFreq⟩ := hFreq ε' hε' hε'₁
  obtain ⟨lam₀, hlam₀, hfield⟩ := hfield ε' hε' hε'₀ Cε₀ hCε₀
  let lam := lam₀ / 2
  have hlam : 0 < lam := by positivity
  obtain ⟨Z, CF, hZ, hCF, kF, hFbad⟩ :=
    (hFreq Cε₀ le_rfl).2 lam hlam l₁ l₂ hl₁ hl₁₂ hl₂ (1 / 4) D (by norm_num) hD
  obtain ⟨C₀, Bmax, hC₀, hBmax, kField, hField⟩ := hfield lam hlam
    (by dsimp only [lam]; linarith only [hlam₀]) l₁ l₂ υ hl₁ hl₁₂ hl₂ hυ (by linarith only [hυ',
      hll])
    Z (A₀ + 1) (zero_le_one.trans hZ) (by linarith only [hA₀])
  let ξ := Real.exp (-2 * (Real.log 2 + (D + 6) / a))
  have hξ : 0 < ξ := Real.exp_pos _
  obtain ⟨CM, hCM, kM, ρM, G, hG, hMoment⟩ :=
    h_approach_moment_of_useful F hU P hP μ hμ C₀ hC₀ 5 (by norm_num) j hj ξ hξ
  clear h_scaleR_growth h_intervalZ_tail_and_freq h_layerEnds_holdsWOP
    h_compact_and_short_of_shellZ_le h_center_of_shellZ_le h_approach_moment_of_useful
  let Cbad := CE + CF + 12
  let Csum := 12 * Cbad ^ (1 / (j : ℝ)) +
    (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
  have hCsum : 0 < Csum := by positivity
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpower : 4 * β + ε / (2 * j) ≤ ε / j := by
    have hβle : β ≤ ε / (16 * j) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 16 * (j : ℝ) by positivity)).mp hβle
    apply (le_div_iff₀ hj₀).mpr
    rw [add_mul, mul_assoc]
    have he : ε / (2 * j) * j = ε / 2 := by field_simp
    rw [he]
    nlinarith only [h, hε]
  obtain ⟨kLog, hLog⟩ := encounter_eventually_log_slack 1 (ε / (2 * j)) 1 (by positivity) one_pos
  have hsize := encounter_tendsto_size
  have hlogBig := (Real.tendsto_log_atTop.comp hsize).eventually_ge_atTop (1 + c⁻¹ ^ 2)
  have hbigυ := ((tendsto_rpow_atTop hυ).comp hsize).eventually_ge_atTop 12
  have hbigβ := ((tendsto_rpow_atTop hβ).comp hsize).eventually_ge_atTop (ρM : ℝ)
  have hbigB := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).comp
    hsize).eventually_ge_atTop
    (2 * Bmax)
  have hbigN := hsize.eventually_ge_atTop (max 3 (10 + 5 * K))
  have hev : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ kR ≤ k ∧ kSc ≤ k ∧ kF ≤ k ∧ kField ≤ k ∧ kM ≤ k ∧ kLog ≤
    k :=
    (eventually_ge_atTop 2).and ((eventually_ge_atTop kR).and ((eventually_ge_atTop kSc).and
      ((eventually_ge_atTop kF).and ((eventually_ge_atTop kField).and
        ((eventually_ge_atTop kM).and (eventually_ge_atTop kLog))))))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hev.and (hlogBig.and (hbigυ.and (hbigβ.and (hbigB.and hbigN)))))
  refine ⟨Csum ^ j, pow_pos hCsum _, k₀, ?_⟩
  intro k hk t ht i₀ i₁ hi hN f g hf
  obtain ⟨⟨hk₂, hkR, hkSc, hkF, hkField, hkM, hkLog⟩, hlogBig, hbigυ, hbigβ, hbigB, hbigN⟩ :=
    hk₀ k hk
  exact encounter_moment_at_scale F P hP μ k hk₂ t ht j hj ε β a c lam₁ υ A₀ l₁ l₂ c₁ uStar ε' Cε₀
    lam Z Cp Bp K CE CF CM C₀ Bmax hε ha hK hCE hCF hCM hlam₁ hll rfl rfl hBmax hpower
    (by simpa only [Real.rpow_one, one_mul] using hLog k hkLog) hlogBig hbigυ ρM hbigβ hbigB hbigN
    (hR k hkR).1 (hR k hkR).2 (hEbad ⟨(k, t), hk₂, ht⟩) (hFbad k hkF t ht)
    (hSc k hkSc t ht) G hG (hMoment k hkM t ht) (hField k hkField t ht) i₀ i₁ hi hN f g hf


open Classical in
/-- The rare-event bound (o:rare, pl:4039–4043), using the second moment. -/
theorem setLIntegral_encounterSet_card_le_of_useful_of_inputs (F : Measure ℝ≥0)
  [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (hlam₁ : 0 < lam₁) (hlam₁' : lam₁ < 1
      / 20)
    (hυ : 0 < υ) (hυ' : υ < lam₁ / 2) (hA₀ : 1 ≤ A₀) :
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4))) := by
  intro b hb CB hCB
  obtain ⟨C, hC, k₀, h⟩ := encounterSet_moment_le_of_useful_of_inputs
    h_scaleR_growth h_intervalZ_tail_and_freq h_layerEnds_holdsWOP h_compact_and_short_of_shellZ_le
    h_center_of_shellZ_le h_approach_moment_of_useful F hU P hP μ hμ lam₁ υ A₀
    hlam₁ hlam₁' hυ hυ' hA₀ 2 (by norm_num) (b / 2) (by linarith only [hb])
  refine ⟨Real.sqrt (C * CB), by positivity, max 1 k₀, ?_⟩
  intro k hk t ht i₀ i₁ hi hN f g hf B hB
  have hn : (0 : ℝ) < ((k ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans
      hk)) 20
  exact encounter_setLIntegral_le_of_second_moment P _
    (measurable_encounterSet_card ..) B hn hC hCB
    (h k ((le_max_right _ _).trans hk) t ht i₀ i₁ hi hN f g hf) hB

end

end FPPCurvature
