/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.LabRep83

/-!
# Lemma 8.3: representation positions for the transported (`Y`-sort) labels

For an injection `e : E(I) → N` (`Y ≅ F(Z)` inside `L`), a set closed under the transported
labels and containing the `e`-images of the skeleton points at the chosen positions of its
`range e`-elements meets `range e` exactly in `e(F(Z_S))`, `Z_S` its chart.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace AEC
namespace Lab83

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K}
  {I : Type u} [LinearOrder I] [Nonempty I] {N : Type u} (e : (E.obj I).carrier → N)


/-- The chart of `S ⊆ N` through `e`: positions whose transported skeleton points lie in `S`. -/
def chartT (S : Set N) : Set I := {z | e (E.skeleton z) ∈ S}


end Lab83
end AEC
