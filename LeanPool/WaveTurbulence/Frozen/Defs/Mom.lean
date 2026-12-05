/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mom

Deng–Hani, L308-L310 (inner product), L299-L307 (k in R^d). Frozen by ruling D6
(`docs/DECISIONS.md#D6`); do not edit.
-/

@[expose] public section

noncomputable section

open Complex Set
open scoped InnerProductSpace ENNReal

namespace WaveTurbulence

/-- Momentum space `ℝ^d` with the Euclidean inner product `⟨k, ℓ⟩ = ∑ kʲ ℓʲ` (DH (COL), §1.1). -/
abbrev Mom (d : ℕ) := EuclideanSpace ℝ (Fin d)

end WaveTurbulence
