/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Model

/-! # Directed system -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A nonempty directed diagram of `τ`-embeddings. The index is a preorder in which
every two indices have a common upper bound, and the transition maps compose. -/
structure DirectedSystem (τ : Tau.{u}) where
  /-- The index type of the directed system. -/
  ι : Type u
  nonempty : Nonempty ι
  /-- The directed relation determining which stage transitions are available. -/
  rel : ι → ι → Prop
  refl : ∀ i, rel i i
  trans : ∀ {i j k}, rel i j → rel j k → rel i k
  directed : ∀ i j, ∃ k, rel i k ∧ rel j k
  /-- The model at each stage of the system. -/
  obj : ι → Model τ
  /-- The structure embedding along a transition in the index relation. -/
  map : ∀ {i j}, rel i j → Language.Embedding τ (obj i).carrier (obj j).carrier
  map_refl : ∀ i, map (refl i) = Language.Embedding.refl τ (obj i).carrier
  map_trans : ∀ {i j k} (hij : rel i j) (hjk : rel j k),
    map (trans hij hjk) = (map hjk).comp (map hij)

end
end AEC
