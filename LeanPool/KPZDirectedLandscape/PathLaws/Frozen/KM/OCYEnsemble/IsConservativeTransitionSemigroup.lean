/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Kernel.Composition.Comp
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState

/-! # Is conservative transition semigroup -/

@[expose] public section

open ProbabilityTheory
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- A Markov kernel family with identity at time zero and the semigroup composition law. -/
def isConservativeTransitionSemigroup (N : ℕ)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧ K 0 = Kernel.id ∧
    ∀ u v, K (u + v) = Kernel.comp (K v) (K u)

end PathLaws.Polymer.OCY

end
