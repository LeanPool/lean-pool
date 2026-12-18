/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.SupportTerm
public import LeanPool.AbstractElementaryCategoricity.Section3.Cut

/-! # Presentation record -/

@[expose] public section

namespace AEC
section

universe u

/-- A presentation record of a tuple in an order presentation, as in Section 3.2.
It retains the labels, the order and equality diagram of the flattened argument
positions, and the occupancy of every cut of those positions. -/
structure PresentationRecord (lab : Type u) (arity : lab → ℕ) (flat : Type u)
    [LinearOrder flat] where
  /-- The tuple coordinates represented by the presentation record. -/
  index : Type u
  /-- The term label representing each coordinate. -/
  label : index → lab
  /-- The supporting positions of a coordinate's representing term. -/
  arg : ∀ i, Fin (arity (label i)) → flat
  arg_mono : ∀ i, StrictMono (arg i)
  /-- Which cuts of the flattened support are occupied in the presenting order. -/
  occupied : Cut flat → Prop

end
end AEC
