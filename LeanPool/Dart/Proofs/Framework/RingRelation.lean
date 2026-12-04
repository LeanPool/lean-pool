/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Morita.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# DaRT's ring relations

The predicates below describe ring relations used by the metaproperty transport lemmas in
`RingRelationMeta`. A relation `Relation A B` reads with `A` as the first ring and `B` as the
second. The definitions express the relationships up to ring isomorphism.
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

/-- DaRT `CENTER_OF` ("is the center of", the range of `MP10`): `A ≅ Z(B)`. -/
def CenterOf (A : Type u) (B : Type v) [Ring A] [Ring B] : Prop :=
  Nonempty (A ≃+* Subring.center B)

end DartLean
