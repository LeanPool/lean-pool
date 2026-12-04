/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Morita.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.FiniteType
public import LeanPool.Dart.Proofs.NCAdicCompletion.Algebra

/-!
# DaRT's ring relations

DaRT's `relation/data.yaml` records facts `RINGRELATION_<n> : first <relation_type> second`
between two DaRT rings. This file gives one `Prop`-valued predicate per relation type that
actually occurs in that table, read as "`A` *relation* `B`" with `A = first`, `B = second`
(e.g. `SubringOf R6 R101` for `RINGRELATION_000001: RING_000006 SUBRING_OF RING_000101`).

Every predicate is up to ring isomorphism, matching DaRT (`RING_000007` "is" the polynomial
ring over `RING_000002` even though the two Lean types are only isomorphic, or here even
definitionally equal).

Each individual relation is formalized as `theorem RR_<n>` in
`DartLean/Slop/RingRelations/RR_<n>.lean`.

The meanings follow RingApp's `RingRelation.RelationType` labels (`ringapp/models.py`):
`SUBRING_OF` "is a subring of", `IMAGE_OF` "is a homomorphic image of", `MORITA_EQ_TO`
"is Morita equivalent to", `CORNER_OF` "is a corner ring of", `FULL_CORNER_OF` "is a full corner
ring of", `MATRIX_RING_OF` "is a matrix ring of", `POLYNOMIAL_RING_OF` "is the polynomial ring
of", `POWER_SERIES_OF` "is the power series ring of", `LOCALIZATION_OF` "is a localization of",
`RING_OF_QUOTIENTS_OF` "is the full ring of quotients of", `CENTER_OF` "is the center of".
RingApp has three further types that DaRT's table does not use yet. Two are defined here, for
this repository's own relations (`RR1000nn`): `FG_ALGEBRA_OVER` "is a finitely generated algebra
over" and `COMPLETION_OF` "is the completion of". The third, `INTEGRAL_CLOSURE_OF` "is the
integral closure of", has no predicate here.
-/

@[expose] public section

universe u v

namespace DartLean

open Polynomial PowerSeries

/-- DaRT `SUBRING_OF`: `A` is isomorphic to a (unital) subring of `B`. -/
def SubringOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ f : A →+* B, Function.Injective f

/-- DaRT `IMAGE_OF`: `A` is a homomorphic image of `B`. -/
def ImageOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ f : B →+* A, Function.Surjective f

/-- DaRT `MORITA_EQ_TO`: `A` and `B` are Morita equivalent. Mathlib's `IsMoritaEquivalent`
requires both rings in the same universe. -/
def MoritaEqTo (A B : Type u) [Ring A] [Ring B] : Prop :=
  IsMoritaEquivalent ℤ A B

/-- DaRT `CORNER_OF`: `A ≅ eBe` for some idempotent `e` of `B`. -/
def CornerOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ (e : B) (he : IsIdempotentElem e), Nonempty (A ≃+* he.Corner)

/-- DaRT `FULL_CORNER_OF`: `A ≅ eBe` for some full idempotent `e` of `B` (`BeB = B`). -/
def FullCornerOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ (e : B) (he : IsIdempotentElem e), TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (A ≃+* he.Corner)

/-- DaRT `MATRIX_RING_OF`: `A ≅ Mₙ(B)` for some `n > 0` (the same range as `MP2`). -/
def MatrixRingOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (A ≃+* Matrix (Fin n) (Fin n) B)

/-- DaRT `POLYNOMIAL_RING_OF`: `A ≅ B[X]`. -/
def PolynomialRingOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  Nonempty (A ≃+* B[X])

/-- DaRT `POWER_SERIES_OF`: `A ≅ B⟦X⟧`. -/
def PowerSeriesOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  Nonempty (A ≃+* B⟦X⟧)

/-- DaRT `LOCALIZATION_OF`: `A ≅ S⁻¹B` for some submonoid `S` of the commutative ring `B`. -/
def LocalizationOf (A : Type u) (B : Type v) [Ring A] [CommRing B] : Prop :=
  ∃ S : Submonoid B, Nonempty (A ≃+* Localization S)

/-- DaRT `RING_OF_QUOTIENTS_OF`: `A` is the full (classical) ring of quotients of the commutative
ring `B`, i.e. `A ≅ B[(nonzerodivisors)⁻¹]`. -/
def RingOfQuotientsOf (A : Type u) (B : Type v) [Ring A] [CommRing B] : Prop :=
  Nonempty (A ≃+* FractionRing B)

/-- DaRT `CENTER_OF` ("is the center of", the range of `MP10`): `A ≅ Z(B)`. -/
def CenterOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  Nonempty (A ≃+* Subring.center B)

/-- DaRT `FG_ALGEBRA_OVER` ("is a finitely generated algebra over", commutative rings only, the
range of `MP15`): `A` is a finitely generated `B`-algebra for some `B`-algebra structure. Not
(yet) used by any row of DaRT's relation table, only by this repository's own relations; the
closure has no relation kind for it. -/
def FgAlgebraOver (A : Type u) (B : Type v) [CommRing A] [CommRing B] : Prop :=
  ∃ _ : Algebra B A, Algebra.FiniteType B A

/-- DaRT `COMPLETION_OF` ("is the completion of"): `A ≅ B̂_I`, the `I`-adic completion of `B` at
a proper two-sided ideal `I` — the range of `MP13`. DaRT's `METAPROP_000013` says only "an
ideal": two-sided is the reading under which `lim B/Iⁿ` is a ring, and `I ≠ ⊤` only rules out the
zero ring. Not (yet) used by any row of DaRT's relation
table, only by this repository's own relations, which the closure moves properties along. -/
def CompletionOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  ∃ (I : Ideal B) (_ : I.IsTwoSided), I ≠ ⊤ ∧ Nonempty (A ≃+* NCAdicCompletion I B)

end DartLean
