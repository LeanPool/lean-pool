/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DomainTheory.ContinuousLattice.FunctionSpaces
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_3_3.{u_3, u_4} :
    ∀ {D : Type u_3} {D' : Type u_4} [CompleteLattice D] [CompleteLattice D'],
      Domain.ContinuousLattice.IsContinuousLattice D →
        Domain.ContinuousLattice.IsContinuousLattice D' →
          Domain.ContinuousLattice.IsContinuousLattice (Domain.ContinuousLattice.ScottMap D D') ∧
            Eq (α := TopologicalSpace (Domain.ContinuousLattice.ScottMap D D'))
              Domain.ContinuousLattice.scottTopologicalSpace
              (Domain.ContinuousLattice.scottMapPointwiseTopology D D') :=
  _root_.Domain.ContinuousLattice.theorem_3_3
