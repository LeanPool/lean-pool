/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PositiveInvariantSubspace
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_positive_cyclic_contraction :
    ∃ (T : PositiveInvariantSubspace.Op ℂ ↥PositiveInvariantSubspace.H),
      PositiveInvariantSubspace.LatticePositive T ∧
        ‖T‖ ≤ 1 ∧
          spectralRadius ℂ T = 0 ∧
            ∀ (f : ↥PositiveInvariantSubspace.H),
              f ≠ 0 → PositiveInvariantSubspace.Cyclic T f :=
  _root_.PositiveInvariantSubspace.positive_cyclic_contraction

public theorem problem_real_restriction_corollary :
    have R :=
      PositiveInvariantSubspace.realRestriction
        PositiveInvariantSubspace.constructedOperator;
    PositiveInvariantSubspace.RealLatticePositive R ∧
      ‖R‖ ≤ 1 ∧
        spectralRadius ℝ R = 0 ∧
          Filter.Tendsto (fun (n : ℕ) ↦ ‖R ^ n‖ ^ (1 / (↑n : ℝ))) Filter.atTop (nhds 0) ∧
            (∀ (f : ↥PositiveInvariantSubspace.HR),
                Eq (α := ↥PositiveInvariantSubspace.H)
                  ((PositiveInvariantSubspace.constructedOperator :
                        ↥PositiveInvariantSubspace.H → ↥PositiveInvariantSubspace.H)
                      ((PositiveInvariantSubspace.realInclusion :
                          ↥PositiveInvariantSubspace.HR → ↥PositiveInvariantSubspace.H)
                        f) :
                    ↥PositiveInvariantSubspace.H)
                  ((PositiveInvariantSubspace.realInclusion :
                        ↥PositiveInvariantSubspace.HR → ↥PositiveInvariantSubspace.H)
                      ((R : ↥PositiveInvariantSubspace.HR → ↥PositiveInvariantSubspace.HR)
                        f) :
                    ↥PositiveInvariantSubspace.H)) ∧
              ∀ (f : ↥PositiveInvariantSubspace.HR),
                f ≠ 0 → PositiveInvariantSubspace.Cyclic R f :=
  _root_.PositiveInvariantSubspace.real_restriction_corollary

public theorem problem_invariant_subspace_counterexamples :
    TopologicalSpace.SeparableSpace ↥PositiveInvariantSubspace.H ∧
      ¬FiniteDimensional ℂ ↥PositiveInvariantSubspace.H ∧
        (∀ (M : Submodule ℂ ↥PositiveInvariantSubspace.H),
            PositiveInvariantSubspace.ClosedInvariant
                PositiveInvariantSubspace.constructedOperator M →
              M = ⊥ ∨ M = ⊤) ∧
          TopologicalSpace.SeparableSpace ↥PositiveInvariantSubspace.HR ∧
            ¬FiniteDimensional ℝ ↥PositiveInvariantSubspace.HR ∧
              ∀ (M : Submodule ℝ ↥PositiveInvariantSubspace.HR),
                PositiveInvariantSubspace.ClosedInvariant
                    (PositiveInvariantSubspace.realRestriction
                      PositiveInvariantSubspace.constructedOperator)
                    M →
                  M = ⊥ ∨ M = ⊤ :=
  _root_.PositiveInvariantSubspace.invariant_subspace_counterexamples
