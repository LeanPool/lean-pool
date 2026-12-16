/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! The largest maximizer of an objective on a finite set. -/

public section

namespace FPPCurvature

/-- The supremum of the maximizing locations in the finite set. -/
@[expose] noncomputable def largestArgmax (s : Finset ℝ) (φ : ℝ → ℝ) : ℝ :=
  sSup {y | y ∈ s ∧ ∀ y' ∈ s, φ y' ≤ φ y}

end FPPCurvature
