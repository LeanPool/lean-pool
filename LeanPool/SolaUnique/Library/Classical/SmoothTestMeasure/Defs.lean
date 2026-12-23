/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The submodule of smooth tests in `C₀`

`smoothTestSubmodule P Ω hΩ`, for bounded open `Ω`, the span in `C₀(P.carrier Ω, ℝ)`
of the restrictions to the frozen carrier `P.carrier Ω` of the frozen smooth tests
`P.IsSmoothTest Ω` (spec `D b`).
-/

@[expose] public section

open scoped ZeroAtInfty

namespace PLaplace

/-- The restrictions to the carrier `P.carrier Ω` of the smooth tests of the problem `P`, for
bounded open `Ω`, as a submodule of `C₀(P.carrier Ω, ℝ)` (spec `D b`). -/
noncomputable def smoothTestSubmodule {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (_hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    Submodule ℝ C₀(P.carrier Ω, ℝ) :=
  Submodule.span ℝ
    {g | ∃ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ ∧ ∀ x : P.carrier Ω, g x = φ x}

end PLaplace

end
