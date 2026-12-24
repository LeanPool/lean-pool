/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Data.Set.Lattice.Bounded

/-! # Cut -/

@[expose] public section

namespace AEC
section

universe u

/-- A cut of a linear order `L` is a partition `(L⁻, L⁺)` with `L⁻ < L⁺`. -/
structure Cut (α : Type u) [LinearOrder α] where
  /-- The lower part of the cut. -/
  lower : Set α
  /-- The upper part of the cut. -/
  upper : Set α
  union_eq : lower ∪ upper = Set.univ
  disjoint : Disjoint lower upper
  ordered : ∀ a ∈ lower, ∀ b ∈ upper, a < b

end
end AEC
