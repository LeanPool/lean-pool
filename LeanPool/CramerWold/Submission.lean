/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CramerWold
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_euclideanSpace_measure_eq_of_forall_inner_map_eq :
    ∀ {n : ℕ} {μ ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))}
      [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν],
      (∀ (t : EuclideanSpace ℝ (Fin n)),
          Eq (α := MeasureTheory.Measure ℝ)
            (MeasureTheory.Measure.map (fun x ↦ Inner.inner ℝ t x) μ)
            (MeasureTheory.Measure.map (fun x ↦ Inner.inner ℝ t x) ν)) →
        μ = ν :=
  _root_.LeanPool.CramerWold.euclideanSpace_measure_eq_of_forall_inner_map_eq
