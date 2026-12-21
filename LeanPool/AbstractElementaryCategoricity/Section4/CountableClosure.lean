/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.StrictClosure
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleLevel

/-! # Countable closure -/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- A closure point in the sense of the construction after Proposition 4.3:
a strong limit of countable cofinality, strictly closed under each listed bound. -/
class IsClosurePoint (bounds : Set (Cardinal.{u} → Cardinal.{u})) (μ : Cardinal.{u}) : Prop where
  working : IsWorkingLevel μ
  closed : ∀ u ∈ bounds, StrictlyClosed u μ

end
end AEC
