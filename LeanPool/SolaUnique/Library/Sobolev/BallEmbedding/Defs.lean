/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Topology.Sets.Opens

/-!
# Definitions for round Euclidean balls

the open
Euclidean ball `euclidBall x₀ R`, for the frozen length `PLaplace.len`, bundled as an `Opens`.
-/

@[expose] public section

namespace PLaplace

/-- The open Euclidean ball `{y | |y - x₀| < R}`, bundled with its openness. -/
def euclidBall {n : ℕ} (x₀ : Fin n → ℝ) (R : ℝ) : TopologicalSpace.Opens (Fin n → ℝ) :=
  ⟨{y | len (y - x₀) < R}, isOpen_lt (by unfold len dot; fun_prop) continuous_const⟩

end PLaplace

end
