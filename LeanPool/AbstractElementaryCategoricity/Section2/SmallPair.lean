/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.SmallModel

/-! # Small pair -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A small pair `M ⊆ N`: two small ordinal structures and a `τ`-embedding of the
smaller into the larger. The paper records the pair by the large structure together
with the distinguished subset that is the domain of the small one. -/
structure SmallPair (τ : Tau.{u}) (lam : Cardinal.{u}) where
  /-- The coded target of the embedding. -/
  big : SmallModel τ lam
  /-- The coded source of the embedding. -/
  small : SmallModel τ lam
  /-- The language embedding between the two coded domains. -/
  incl : Language.Embedding τ (↥small.domain) (↥big.domain)

end
end AEC
