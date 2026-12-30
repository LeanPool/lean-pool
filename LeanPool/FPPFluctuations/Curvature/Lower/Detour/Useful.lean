/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Detour.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! # Detour replacement under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology
open SimpleGraph

/-- `s:detour` (pl:1454–1529): a portion of the prefix `γ` of `π₁` ending at `z'` has a replacement
inside `B(z, D S)` by three paths, the middle one of strict type 2; charging `Tmin` per middle
edge, it saves `c_* S`. -/
theorem detour_replacement_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℕ) (A₀ a κ : ℝ) (hA₀ : 0 < A₀) (ha : 0 < a)
    (hκ : 0 < κ) :
    ∃ D cstar : ℝ, 1 ≤ D ∧ 0 < cstar ∧ ∃ η S₀ D₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ 1 ≤ D₀ ∧
    ∀ S : ℝ, S₀ ≤ S →
    ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p lag : ℝ) (ψ : ℤ → ℝ),
      2 ≤ n → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∀ (ω : Config 1) (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
        (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
        (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
      IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ' →
      let z := Q.getVert r
      let z' := Q.getVert (r + 1)
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
      ∃ (k₁ : ℕ) (u w : Vertex 1) (σ₁ : (latticeGraph 1).Walk (γ.getVert k₁) u)
        (σ₂ : (latticeGraph 1).Walk u w) (σ₃ : (latticeGraph 1).Walk w z'),
        k₁ ≤ γ.length ∧
        σ₁.IsPath ∧ σ₂.IsPath ∧ σ₃.IsPath ∧
        IsStripWalk 0 n σ₁ ∧ IsStripWalk 0 n σ₂ ∧ IsStripWalk 0 n σ₃ ∧
        (∀ x ∈ σ₁.support ++ σ₂.support ++ σ₃.support, ‖point x - point z‖ ≤ D * S) ∧
        (∀ x ∈ σ₂.support, PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) ∧
        ENNReal.ofReal ((walkCost ω σ₁ : ℝ) + (minWeight F : ℝ) * σ₂.length +
            (walkCost ω σ₃ : ℝ) + cstar * S) ≤
          stripTime 0 n ω (γ.getVert k₁) z' := by
  exact detour_replacement_of_useful_of_inputs secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ K A₀ a κ hA₀ ha hκ

end FPPCurvature
