/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedSystem

/-! # Direct limit -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A direct limit of a directed system: compatible canonical embeddings that jointly
cover the limit carrier. -/
structure DirectLimit {τ : Tau.{u}} (S : DirectedSystem τ) where
  /-- The limiting structure of the directed system. -/
  obj : Model τ
  /-- The canonical embedding of each stage into the direct limit. -/
  canon : ∀ i, Language.Embedding τ (S.obj i).carrier obj.carrier
  compat : ∀ {i j} (hij : S.rel i j), (canon j).comp (S.map hij) = canon i
  joint : ∀ x : obj.carrier, ∃ i, ∃ y : (S.obj i).carrier, canon i y = x

end
end AEC
