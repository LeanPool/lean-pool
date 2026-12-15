/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P33.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000568 -/

@[expose] public section

universe u

namespace DartLean

namespace T568

variable {R : Type u} [Ring R]

/-- In a local ring every nilpotent element lies in the Jacobson radical.

Equivalently: `R / J(R)` is a division ring, hence reduced, so a nilpotent element dies in the
quotient. A nilpotent element of a nontrivial ring is never a unit (Mathlib's
`IsNilpotent.not_isUnit`, using `Nontrivial R` from `IsLocalRing`), and every nonunit of a local
ring lies in `J(R)` (`IsLocalRing.mem_jacobson_of_not_isUnit`,
`DartLean/Slop/Radicals/LocalRingBasic.lean`). -/
theorem mem_jacobson_of_isNilpotent [IsLocalRing R] {x : R} (hx : IsNilpotent x) :
    x ∈ Ring.jacobson R :=
  IsLocalRing.mem_jacobson_of_not_isUnit hx.not_isUnit

end T568

variable {R : Type u} [Ring R]

/-- DART `LOG_000568`: *"ring is local AND ring is nil radical `===>` ring is NI ring."*

All three properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** `P22` ("nil radical") says every element of `J(R)` is nilpotent. Conversely, in a local
ring every nilpotent element lies in `J(R)` (`T568.mem_jacobson_of_isNilpotent`, the elementwise
form of "`R/J(R)` is a division ring, hence reduced"). So the set of nilpotents is *exactly*
`Ring.jacobson R`, which is a two-sided ideal — and that is precisely `P33` ("NI ring"), whose
three clauses (closure under addition and under left/right multiplication) are then read off from
`Ideal.add_mem` / `Ideal.mul_mem_left` / `Ideal.mul_mem_right`. -/
@[dart_ring_theorem]
theorem T568 : P23 R ∧ P22 R → P33 R := by
  dsimp only [P23, P22, P33, SymmetricRingProperty.coe_apply]
  rintro ⟨hloc, hnil⟩
  have hmem : ∀ x : R, IsNilpotent x → x ∈ Ring.jacobson R := fun x hx =>
    @T568.mem_jacobson_of_isNilpotent R _ hloc x hx
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · exact hnil _ (Ideal.add_mem _ (hmem a ha) (hmem b hb))
  · exact hnil _ (Ideal.mul_mem_left _ r (hmem a ha))
  · exact hnil _ (Ideal.mul_mem_right r _ (hmem a ha))

end DartLean
