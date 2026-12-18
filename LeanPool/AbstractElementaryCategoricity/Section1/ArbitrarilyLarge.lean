/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.AbstractElementaryClass

/-! # Arbitrarily large -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- `K` has arbitrarily large models: above every cardinal there is a larger model. -/
class ArbitrarilyLarge (K : AbstractElementaryClass.{u}) : Prop where
  large : ∀ κ : Cardinal.{u}, ∃ M : Model K.τ, K.Mem M ∧ κ ≤ Model.card M

end
end AEC
