/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Language

/-! # Model -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A `τ`-structure. The paper writes `|M|` for the universe of `M`. -/
structure Model (τ : Tau.{u}) where
  /-- The underlying type on which the language is interpreted. -/
  carrier : Type u
  /-- Interpretations of the language symbols on the carrier. -/
  str : τ.Structure carrier

instance (τ : Tau.{u}) (M : Model τ) : τ.Structure M.carrier := M.str

namespace Model

variable {τ : Tau.{u}}

/-- The universe `|M|`. -/
def underlying (M : Model τ) : Type u := M.carrier

/-- The cardinality `‖M‖`. -/
def card (M : Model τ) : Cardinal.{u} := #M.carrier

end Model

end
end AEC
