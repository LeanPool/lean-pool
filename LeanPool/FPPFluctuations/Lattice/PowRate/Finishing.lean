/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate
public import Mathlib.Analysis.Convex.Segment
import LeanPool.FPPFluctuations.Lattice.PowRate
import LeanPool.FPPFluctuations.Lattice.PowTube
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing

/-! Unconditional exports for POW-RATE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem pow_corRate_secants_of_log_direction
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hdir : ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K)) :
    ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
      ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
        let u := corRate P μ k v r
        let w := corRate P μ k v t
        0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal) := by
  exact pow_corRate_secants_of_log_direction_of_inputs @pow_walk_straight_in_tube_of_log_direction
    @isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ hdir

end FPPLattice
