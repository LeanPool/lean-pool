/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P30.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000095 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000095`: a local ring is "top simple Artinian", i.e. `R ⧸ J(R)` is a simple Artinian
ring (`P23 ⟹ P30`).

The mathematical content is the classical fact that for a
(not necessarily commutative) local ring the Jacobson radical is exactly the set of nonunits, so
`R ⧸ J(R)` is a *division ring* — and division rings are both simple
(`DivisionRing.isSimpleRing`) and Artinian (`DivisionRing.instIsArtinianRing`).

Mathlib's noncommutative `IsLocalRing` API only provides that nonunits are closed under addition;
the extra ingredients, from `DartLean/Slop/Radicals/LocalRingBasic.lean`, are that a local ring is
Dedekind-finite (so a one-sided inverse is two-sided, whence `y * x * z` a unit forces `x` a
unit), which in turn rests on idempotents in a local ring being trivial.

This holds for an arbitrary (possibly noncommutative)
local ring. -/
@[dart_ring_theorem]
theorem T95 : P23 R → P30 R := by
  dsimp [P23, P30]
  intro h
  have : IsLocalRing R := h
  have hnt : Nontrivial (R ⧸ Ring.jacobson R) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne
  have hall : ∀ a : R ⧸ Ring.jacobson R, IsUnit a ∨ a = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_cases hx : IsUnit x
    · exact Or.inl (hx.map (Ideal.Quotient.mk (Ring.jacobson R)))
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr (IsLocalRing.mem_jacobson_of_not_isUnit hx))
  let : DivisionRing (R ⧸ Ring.jacobson R) := DivisionRing.ofIsUnitOrEqZero hall
  exact ⟨inferInstance, inferInstance⟩

end DartLean
