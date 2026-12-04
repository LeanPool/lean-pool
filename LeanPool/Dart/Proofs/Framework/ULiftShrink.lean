/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.RingTheory.Finiteness.Small

/-!
# Shrinking finite extensions to the base ring's universe

Generic helpers for the `P_<n>.ulift_iff` lemmas of properties quantifying over a finite field
extension (or finite algebra) living in the base ring's *own* universe: a finite `K`-algebra is
`K`-algebra isomorphic to one in `K`'s universe (via `Shrink`, since it is `Small` by
`Module.Finite.small`).
-/

@[expose] public section

universe a b

namespace DartLean

/-- A module-finite `K`-algebra `L` (in any universe) is `K`-algebra isomorphic to a field in
`K`'s own universe (`Shrink.{a} L`), which is again module-finite over `K`. -/
theorem exists_field_shrink {K : Type a} [CommRing K] {L : Type b} [Field L] [Algebra K L]
    (hfin : Module.Finite K L) :
    ∃ (L₀ : Type a) (_ : Field L₀) (_ : Algebra K L₀),
      Module.Finite K L₀ ∧ Nonempty (L₀ ≃ₐ[K] L) := by
  have : Small.{a} L := Module.Finite.small K L
  let e : Shrink.{a} L ≃ₐ[K] L := Shrink.algEquiv K L
  exact ⟨Shrink.{a} L, inferInstance, inferInstance,
    Module.Finite.equiv e.symm.toLinearEquiv, ⟨e⟩⟩

end DartLean
