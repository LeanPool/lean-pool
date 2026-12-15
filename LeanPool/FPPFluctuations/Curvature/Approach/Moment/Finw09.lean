/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Make.Finw09
import LeanPool.FPPFluctuations.Curvature.Approach.Moment.Moment
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CK-MOMENT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

open Classical in
/-- Proposition e:moment (pl:3833–3838): tests `G_z` reading only the weights of `B_z`, specified
before the family, the prices and the exterior, with `P(G_z) ≥ 1 − ε` and
`E(∑_z 1_{E_z(C₀) ∩ G_z})^j ≤ C` under the law with arbitrary fixed weights outside the union of the
boxes and i.i.d. weights inside (`refill`). -/
theorem approach_moment_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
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
          ∂Measure.infinitePi (fun _ : Edge 1 => F) ≤ ENNReal.ofReal C := by
  exact @approach_moment_of_useful_of_inputs
    @approach_make_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
