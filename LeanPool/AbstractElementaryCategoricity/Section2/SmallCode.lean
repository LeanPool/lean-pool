/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.SmallPair

/-! # Small code -/

@[expose] public section

namespace AEC
section

universe u

/-- A set code for an AEC of Löwenheim–Skolem number at most `lam`, in the sense of
Lemma 2.2: which small ordinal structures are allowed, and which small pairs are
allowed. -/
structure SmallCode (τ : Tau.{u}) (lam : Cardinal.{u}) where
  /-- The set of bounded codes for models admitted by the class. -/
  model : Set (SmallModel τ lam)
  /-- The set of bounded codes for admitted strong embeddings. -/
  pair : Set (SmallPair τ lam)
  pair_models : ∀ p ∈ pair, p.big ∈ model ∧ p.small ∈ model

end
end AEC
