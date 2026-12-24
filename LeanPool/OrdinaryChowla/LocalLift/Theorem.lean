/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Positive
public import LeanPool.OrdinaryChowla.StepDrop.Native

/-! # Simultaneous comparison of actual residue averages with global lifts

The base trajectory is fixed in the image of a filtered homomorphism.
The simultaneous exceptions are uniform over the admissible tests,
the residue-wise polynomial lifts and the upper bound on the global
average. The exponent depends only on the step and a bound for the
dimension of the kernel.
-/

@[expose] public section

namespace Chowla.LocalLift

theorem comparison (s k : ℕ) : ∃ m, 2 ≤ m ∧ Comparison s k m :=
  comparison_of_criterion s k (StepDrop.criterion.{0} s)

end Chowla.LocalLift
