/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000113 -/

@[expose] public section

/-- Mathlib's `EuclideanDomain` class bundles its *own* `CommRing` structure (it `extends
CommRing R`), so it can't be used directly as a predicate about an *already-given* `CommRing R`
instance: nothing would tie its `+`/`*` back to the ambient ones. This restates the non-`CommRing`
fields of `EuclideanDomain` (the quotient/remainder data and the well-founded valuation) as a
class about an ambient `CommRing R`, the data-carrying analogue of `IsDivisionRing` for `P2`. -/
class IsEuclideanDomain (R : Type*) [CommRing R] where
  nontrivial : Nontrivial R
  /-- The quotient in division with remainder. -/
  quotient : R → R → R
  /-- The remainder in division with remainder. -/
  remainder : R → R → R
  quotient_zero : ∀ a, quotient a 0 = 0
  quotient_mul_add_remainder_eq : ∀ a b, b * quotient a b + remainder a b = a
  /-- The well-founded relation measuring the size of a remainder. -/
  r : R → R → Prop
  r_wellFounded : WellFounded r
  remainder_lt : ∀ a {b}, b ≠ 0 → r (remainder a b) b
  mul_left_not_lt : ∀ a {b}, b ≠ 0 → ¬ r (a * b) a

/-- The `CommRing`/`+`/`*` of the resulting `EuclideanDomain` are the ambient ones. -/
abbrev IsEuclideanDomain.toEuclideanDomain {R : Type*} [inst : CommRing R] (h : IsEuclideanDomain
    R) :
    EuclideanDomain R :=
  letI := h.nontrivial
  { quotient := h.quotient,
    quotient_zero := h.quotient_zero,
    remainder := h.remainder
    quotient_mul_add_remainder_eq := h.quotient_mul_add_remainder_eq,
    r := h.r
    r_wellFounded := h.r_wellFounded,
    remainder_lt := h.remainder_lt
    mul_left_not_lt := h.mul_left_not_lt }

/-- Obtain the Euclidean predicate from a Euclidean domain. -/
abbrev EuclideanDomain.toIsEuclideanDomain (R : Type*) [inst : EuclideanDomain R] :
    IsEuclideanDomain R where
  nontrivial := inst.toNontrivial
  quotient := inst.quotient
  remainder := inst.remainder
  quotient_zero := inst.quotient_zero
  quotient_mul_add_remainder_eq := inst.quotient_mul_add_remainder_eq
  r := inst.r
  r_wellFounded := inst.r_wellFounded
  remainder_lt := inst.remainder_lt
  mul_left_not_lt := inst.mul_left_not_lt

namespace DartLean

/-- **Euclidean domain** (DART `PROP_000113`).

DaRT follows Jacobson, *Basic Algebra I*, §2.16 (`CITE_000284`), whose Euclidean function is
`ℕ`-valued. Mathlib's `EuclideanDomain` (mirrored by `IsEuclideanDomain`) only asks for a
well-founded relation `r` of arbitrary rank (Motzkin's transfinite notion), which is strictly
weaker: M. Nagata, *On Euclid algorithm*, in *C. P. Ramanujam — A Tribute*, TIFR Studies in
Math. 8, Springer 1978, 175–186, gives a domain that is Euclidean only for an order type `ω²`
function; see also J.-J. Hiblot, C. R. Acad. Sci. Paris Sér. A 281 (1975) A411–A414, and
C. J. Conidis, P. P. Nielsen, V. Tombs, *Transfinitely valued Euclidean domains have arbitrary
indecomposable order type*, Comm. Algebra 47 (2019), arXiv:1703.02631. The extra `δ : R → ℕ`
strictly monotone along `r` says the rank of `r` is `< ω`, i.e. recovers Jacobson's notion.

`IsEuclideanDomain` is data-carrying, so it is existentially quantified. -/
@[dart_property]
def P113 : SymmetricRingProperty := .ofCommRingProperty
  (fun R => ∃ h : IsEuclideanDomain R, ∃ δ : R → ℕ, ∀ x y, h.r x y → δ x < δ y)
  (fun {R S} _ _ φ ⟨h, δ, hδ⟩ => by
    let := h.toEuclideanDomain
    exact ⟨φ.symm.euclideanDomain.toIsEuclideanDomain, δ ∘ φ.symm, fun x y hxy => hδ _ _ hxy⟩)

/-- A Mathlib `EuclideanDomain` whose relation is bounded by an `ℕ`-valued function is `P113`. -/
theorem P113.of_euclideanDomain (R : Type*) [EuclideanDomain R] (δ : R → ℕ)
    (hδ : ∀ x y : R, EuclideanDomain.r x y → δ x < δ y) : P113 R :=
  ⟨⟨⟨mul_comm⟩⟩, EuclideanDomain.toIsEuclideanDomain R, δ, hδ⟩

open Classical in
/-- A field is `P113`, with `δ 0 = 0` and `δ x = 1` otherwise. -/
theorem P113.of_field (K : Type*) [Field K] : P113 K :=
  P113.of_euclideanDomain K (fun x => if x = 0 then 0 else 1) fun x y ⟨hx, hy⟩ => by
    simp [hx, hy]

section

universe v w


theorem P113.ulift_iff : RingPropertyULifts.{v, w} P113 P113 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, h, δ, hδ⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    let _ := h.toEuclideanDomain
    exact ⟨hcommR, ULift.ringEquiv.symm.euclideanDomain.toIsEuclideanDomain,
      δ ∘ ULift.ringEquiv.symm, fun x y hxy => hδ _ _ hxy⟩
  · rintro ⟨hcomm, h, δ, hδ⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    let _ := h.toEuclideanDomain
    exact ⟨hcommU, ULift.ringEquiv.euclideanDomain.toIsEuclideanDomain,
      δ ∘ ULift.ringEquiv, fun x y hxy => hδ _ _ hxy⟩

end

end DartLean
