/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Basic

/-! # Bounded at -/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- A list indexed by `ι` is bounded at a level `μ` when its cardinality is strictly
less than `μ`. -/
def BoundedAt (μ : Cardinal.{u}) (ι : Type u) : Prop :=
  #ι < μ

end
end AEC
