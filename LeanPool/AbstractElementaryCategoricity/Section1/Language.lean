/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.ModelTheory.Basic

/-! # Language -/

@[expose] public section

namespace AEC
section

universe u

/-- The paper's language `τ`: a set-sized finitary first-order language.
Symbols are mathlib's `FirstOrder.Language`. -/
abbrev Tau := FirstOrder.Language.{u, u}

/-- The cardinality `|τ|` of the set of symbols of `τ`. -/
def languageCard (τ : Tau.{u}) : Cardinal.{u} := τ.card

end
end AEC
