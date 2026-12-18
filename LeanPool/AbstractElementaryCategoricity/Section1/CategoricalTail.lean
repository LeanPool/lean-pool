/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Categorical

/-! # Categorical tail -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- A tail of cardinals is every cardinal above a fixed bound.
`K` is categorical on a tail when there is `μ` such that `K` is categorical
in every `κ ≥ μ`. -/
class CategoricalOnTail (K : AbstractElementaryClass.{u}) : Prop where
  tail : ∃ μ : Cardinal.{u}, ∀ κ : Cardinal.{u}, μ ≤ κ → Categorical K κ

end
end AEC
