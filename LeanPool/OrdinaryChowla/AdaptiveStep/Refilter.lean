/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.AdaptiveStep.Reduction
import LeanPool.OrdinaryChowla.Progressions.Nilpotent.SimultaneousNiltestFactorization
import LeanPool.OrdinaryChowla.Progressions.Estimates.AdaptedDiagramNativeExternalNet

/-! # Refiltration of one biased vertical test -/

@[expose] public section
open OAI.Erdos3

namespace Chowla.AdaptiveStep

universe u

theorem refilter (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C :=
  refilter_of_inputs
    (exists_lattice_normalized_niltest_factorization (s + 1) (Nat.succ_pos s))
    RationalFilteredNilmanifold.exists_controlled_refiltration_model

end Chowla.AdaptiveStep
