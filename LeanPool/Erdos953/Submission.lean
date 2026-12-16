/-
Copyright (c) 2026 ProofMesh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ProofMesh contributors
-/
module

public import LeanPool.Erdos953
meta import LeanPoolLinters.Challenge

/-! # Main theorem statement -/

challenge_pair

public theorem problem_square_root_area_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ radiusThreshold : ℝ, 1 ≤ radiusThreshold ∧
      ∀ radius : ℝ, radiusThreshold ≤ radius →
        ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
          (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < radius) ∧
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
            ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
          c * Real.sqrt radius ≤ MeasureTheory.volume.real A :=
  Erdos953.square_root_area_lower_bound
