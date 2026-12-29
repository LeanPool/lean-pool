/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.DFan.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Compare.Constants

/-!
# The auxiliary cone

Geometry needed for transferring grid inclusions via a surrogate.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Compare

variable {L Λ : Type*} [Lattice L] [OrderBot L]

/-- The auxiliary cone properties in a lattice with packets, spans 1. -/
structure Prism (r : L → ℝ) (hi : L) (V G : Λ → ℝ → L) (d : L) : Prop where
  le : d ≤ hi
  cost : r d ≤ (2 * τ) * r hi
  left (g) : V g δ ⊓ G g σ ≤ d
  right (g) : V g σ ⊓ G g δ ≤ d
  meet (g) : (pack * τ - 2 * τ^2) * r hi ≤ r (d ⊓ (V g pack ⊓ G g pack))

end OAI.NumberTheory.BSD.RADCOM.Compare
