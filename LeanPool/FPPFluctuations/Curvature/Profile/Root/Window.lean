/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Window estimates at the two scales covering all chord pairs of a doubling step. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Allowed passage-time error in the profile window at this scale. -/
noncomputable def profileRootWindowError (μ : PtNorm 1) (t r C v : ℝ) (x y : Vertex 1) : ℝ :=
  C * (v + Real.log (profileH μ t 0 r x y)) ^ C * scaleR μ r t

/-- The lower passage-time bound in the profile window after the prescribed error allowances. -/
def ProfileRootWindowGood (μ : PtNorm 1) (t r u ε C : ℝ) (Z : Config 1 → ℝ)
    (ω : Config 1) : Prop :=
  ∀ x y : Vertex 1, 0 ≤ x.1 → (y.1 : ℝ) ≤ 8 * r →
    r ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * r →
    let l := ((y.1 - x.1 : ℤ) : ℝ)
    let w := lineOffset t 0 (y - x)
    let K := profileK μ t l w
    let E := profileRootWindowError μ t r C (Z ω) x y
    (1 - ε) * K - E ≤ (passageTime ω x y : ℝ) -
        tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
      (|w| ≤ u * l → (stripTime x.1 y.1 ω x y).toReal -
        tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤ (1 + ε) * K + E)

theorem exists_measure_profileRoot_windows (h_profile_cost_window_of_useful : ∀ (F : Measure ℝ≥0)
  [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ u : ℝ, 0 < u ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ r : ℝ, 2 ≤ r → ∀ v : ℝ, 1 ≤ v →
        ∃ Z₁ Z₂ : Config 1 → ℝ,
          (∀ ω, 1 ≤ Z₁ ω) ∧ (∀ ω, 1 ≤ Z₂ ω) ∧
          P {ω | ¬ (ProfileRootWindowGood μ t r u ε C Z₁ ω ∧ Z₁ ω ≤ v ∧
                    ProfileRootWindowGood μ t (2 * r) u ε C Z₂ ω ∧ Z₂ ω ≤ v)} ≤
            ENNReal.ofReal (2 * C * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨u, hu, h⟩ := h_profile_cost_window_of_useful F hU P hP μ hμ
  refine ⟨u, hu, fun ε hε => ?_⟩
  obtain ⟨c, C, θ, hc, hC, hθ, ht⟩ := h ε hε
  refine ⟨c, C, θ, hc, hC, hθ, fun t ht' r hr v hv => ?_⟩
  obtain ⟨Z₁, _, h₁, ht₁, hw₁⟩ := ht t ht' r hr 0 0
  obtain ⟨Z₂, _, h₂, ht₂, hw₂⟩ := ht t ht' (2 * r) (by linarith) 0 0
  refine ⟨Z₁, Z₂, h₁, h₂, ?_⟩
  have hgood : ∀ᵐ ω ∂P, ProfileRootWindowGood μ t r u ε C Z₁ ω ∧
      ProfileRootWindowGood μ t (2 * r) u ε C Z₂ ω := by
    filter_upwards [hw₁, hw₂] with ω hω₁ hω₂
    constructor
    · intro x y hx hy hl hh
      obtain ⟨hlo, hhi⟩ := hω₁ x y (by exact_mod_cast hx) (by simpa only [zero_add] using hy) hl hh
      exact ⟨hlo, fun h => (hhi h).1⟩
    · intro x y hx hy hl hh
      obtain ⟨hlo, hhi⟩ := hω₂ x y (by exact_mod_cast hx) (by simpa only [zero_add] using hy) hl hh
      exact ⟨hlo, fun h => (hhi h).1⟩
  have hsub : {ω | ¬ (ProfileRootWindowGood μ t r u ε C Z₁ ω ∧ Z₁ ω ≤ v ∧
      ProfileRootWindowGood μ t (2 * r) u ε C Z₂ ω ∧ Z₂ ω ≤ v)} ≤ᵐ[P]
      {ω | v < Z₁ ω} ∪ {ω | v < Z₂ ω} := by
    filter_upwards [hgood] with ω hω hbad
    by_contra hout
    exact hbad ⟨hω.1, le_of_not_gt (fun h => hout (Or.inl h)),
      hω.2, le_of_not_gt (fun h => hout (Or.inr h))⟩
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (ht₁ v hv) (ht₂ v hv)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Either scale serves a pair when both lengths and time coordinates fit the doubling window. -/
theorem profileRoot_window_select (μ : PtNorm 1) (t r u ε C : ℝ) (_hr : 0 ≤ r)
    (Z₁ Z₂ : Config 1 → ℝ) (ω : Config 1)
    (h₁ : ProfileRootWindowGood μ t r u ε C Z₁ ω)
    (h₂ : ProfileRootWindowGood μ t (2 * r) u ε C Z₂ ω) (x y : Vertex 1)
    (_hx : 0 ≤ x.1) (hx' : (x.1 : ℝ) ≤ 2 * r)
    (hlo : r ≤ ((y.1 - x.1 : ℤ) : ℝ)) (hhi : ((y.1 - x.1 : ℤ) : ℝ) ≤ 8 * r) :
    ∃ v Z, ((v = r ∧ Z = Z₁) ∨ (v = 2 * r ∧ Z = Z₂)) ∧
      ProfileRootWindowGood μ t v u ε C Z ω ∧
      (y.1 : ℝ) ≤ 8 * v ∧ v ≤ ((y.1 - x.1 : ℤ) : ℝ) ∧
        ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * v := by
  have he : ((y.1 - x.1 : ℤ) : ℝ) = (y.1 : ℝ) - x.1 := Int.cast_sub _ _
  by_cases h : ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * r
  · exact ⟨r, Z₁, Or.inl ⟨rfl, rfl⟩, h₁, by linarith, hlo, h⟩
  · exact ⟨2 * r, Z₂, Or.inr ⟨rfl, rfl⟩, h₂, by linarith, by linarith, by linarith⟩

end FPPCurvature
