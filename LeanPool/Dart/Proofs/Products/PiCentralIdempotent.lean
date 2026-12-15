/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import LeanPool.Dart.Proofs.Framework.ZeroRingWitness

/-! # The coordinate idempotent of a product, and what it refutes

A product `∏_{i ∈ ι} R_i` over an index set with at least two elements, all factors nontrivial,
carries the **coordinate idempotent** `e_i = Pi.single i 1`: it is idempotent, *central*, nonzero
(because `R i` is nontrivial) and different from `1` (because some other `R j` is nontrivial).
Every ring property that is at bottom an *indecomposability* condition — "no nontrivial central
idempotent", "unique maximal ideal", "simple", "simple modulo `J(R)`", "has a monolith" — is
therefore destroyed by a two-fold product, already in the **finite** case.  So for that whole
family `MP5` (finite products) is false, and `MP6` (arbitrary products) follows for free by
contraposing the generic bridge `MP5_of_MP6`.

This file is the shared engine for that argument, in three layers:

* **the central-idempotent layer** (`centralIdemIdeal` and the four `…_of_central_idempotent`
  refuters) — property-free statements about an arbitrary ring carrying a central idempotent
  `e ∉ {0, 1}`;
* **the `Pi.single` layer** (`piSingle_one_mul`, `isIdempotentElem_piSingle_one`, …) — the
  coordinate idempotent of an arbitrary product is such an element;
* **the witness layer** (`PiPairWitness`, `not_MP5_of_qWitness_pair`) — the concrete
  `Type u` instance `ℚ × ℚ` of the above, packaged so that refuting `MP5 P` for a property `P`
  that holds of a field reduces to refuting `P` for that one ring.

DART-unrecorded infrastructure.
-/

@[expose] public section

universe u

namespace DartLean



/-! ## Central idempotents -/

section CentralIdem

variable {R : Type u} [Ring R] {e : R}

/-- The two-sided ideal `Re = {x | e * x = x}` cut out by a central idempotent `e`.  (For a
central idempotent, `x ∈ Re` is equivalent to `e * x = x`, and this description makes both
one-sided absorption laws immediate.) -/
def centralIdemIdeal (hc : ∀ x : R, e * x = x * e) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | e * x = x}
    (show e * 0 = 0 by rw [mul_zero])
    (fun {x y} (hx : e * x = x) (hy : e * y = y) =>
      show e * (x + y) = x + y by rw [mul_add, hx, hy])
    (fun {x} (hx : e * x = x) => show e * (-x) = -x by rw [mul_neg, hx])
    (fun {x y} (hy : e * y = y) =>
      show e * (x * y) = x * y by rw [← mul_assoc, hc, mul_assoc, hy])
    (fun {x y} (hx : e * x = x) => show e * (x * y) = x * y by rw [← mul_assoc, hx])

@[simp]
theorem mem_centralIdemIdeal (hc : ∀ x : R, e * x = x * e) (x : R) :
    x ∈ centralIdemIdeal hc ↔ e * x = x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem self_mem_centralIdemIdeal (he : IsIdempotentElem e) (hc : ∀ x : R, e * x = x * e) :
    e ∈ centralIdemIdeal hc := by
  simpa using he.eq

/-- From `I ≠ ⊥` extract a nonzero element. -/
theorem exists_ne_zero_of_twoSidedIdeal_ne_bot {I : TwoSidedIdeal R} (h : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 := by
  by_contra hc
  refine h (le_antisymm (fun x hx => (TwoSidedIdeal.mem_bot R).mpr ?_) bot_le)
  by_contra hx0
  exact hc ⟨x, hx, hx0⟩

/-- A nontrivial central idempotent gives a proper nonzero two-sided ideal, so **a ring with a
central idempotent other than `0` and `1` is not simple**. -/
theorem not_isSimpleRing_of_central_idempotent (he : IsIdempotentElem e)
    (hc : ∀ x : R, e * x = x * e) (h0 : e ≠ 0) (h1 : e ≠ 1) : ¬ IsSimpleRing R := by
  intro hs
  have hone : (1 : R) ∈ centralIdemIdeal hc :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ h0 (self_mem_centralIdemIdeal he hc)
  rw [mem_centralIdemIdeal, mul_one] at hone
  exact h1 hone

/-- **A ring with a central idempotent other than `0` and `1` is not local.**  In a local ring the
only idempotents at all are `0` and `1`. -/
theorem not_isLocalRing_of_central_idempotent (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ IsLocalRing R := by
  intro _
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he with h | h
  · exact h0 h
  · exact h1 h

/-- **A central idempotent other than `0` and `1` survives modulo the Jacobson radical**, so
`R ⧸ J(R)` is not simple either.  The point is that `J(R)` contains no nonzero idempotent
(`eq_zero_of_isIdempotentElem_of_mem_jacobson`), applied to `e` and to `1 - e`. -/
theorem not_isSimpleRing_quotient_jacobson_of_central_idempotent (he : IsIdempotentElem e)
    (hc : ∀ x : R, e * x = x * e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ IsSimpleRing (R ⧸ Ring.jacobson R) := by
  have hqidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) e) := by
    unfold IsIdempotentElem
    rw [← map_mul, he.eq]
  have hqc : ∀ x : R ⧸ Ring.jacobson R,
      Ideal.Quotient.mk (Ring.jacobson R) e * x = x * Ideal.Quotient.mk (Ring.jacobson R) e := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul, hc]
  refine not_isSimpleRing_of_central_idempotent hqidem hqc (fun hz => ?_) (fun ho => ?_)
  · exact h0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he
      (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  · have hmem : (1 : R) - e ∈ Ring.jacobson R := by
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      rw [map_sub, map_one, ho, sub_self]
    have := eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub hmem
    exact h1 (sub_eq_zero.mp this).symm

/-- **A ring with a central idempotent other than `0` and `1` has no monolith**, i.e. it is not
subdirectly irreducible: the two two-sided ideals `Re` and `R(1 - e)` are both nonzero, and a
nonzero ideal contained in both would contain a nonzero `x` with `e * x = x` *and*
`(1 - e) * x = x`, forcing `e * x = 0` and hence `x = 0`. -/
theorem not_exists_monolith_of_central_idempotent (he : IsIdempotentElem e)
    (hc : ∀ x : R, e * x = x * e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal R, J ≠ ⊥ → I ≤ J := by
  rintro ⟨I, hI, hmin⟩
  have hc' : ∀ x : R, (1 - e) * x = x * (1 - e) := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h0' : (1 : R) - e ≠ 0 := sub_ne_zero.mpr fun h => h1 h.symm
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_of_twoSidedIdeal_ne_bot hI
  have hle : I ≤ centralIdemIdeal hc :=
    hmin _ fun hb => h0 ((TwoSidedIdeal.mem_bot R).mp (hb ▸ self_mem_centralIdemIdeal he hc))
  have hle' : I ≤ centralIdemIdeal hc' :=
    hmin _ fun hb => h0' ((TwoSidedIdeal.mem_bot R).mp
      (hb ▸ self_mem_centralIdemIdeal he.one_sub hc'))
  have hx : e * x = x := (mem_centralIdemIdeal _ x).mp (hle hxI)
  have hx' : (1 - e) * x = x := (mem_centralIdemIdeal _ x).mp (hle' hxI)
  rw [sub_mul, one_mul, hx, sub_self] at hx'
  exact hx0 hx'.symm

end CentralIdem

/-! ## The coordinate idempotent of a product -/

section PiSingle

variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]

theorem piSingle_one_mul (i : ι) (x : ∀ j, R j) :
    Pi.single i (1 : R i) * x = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem mul_piSingle_one (i : ι) (x : ∀ j, R j) :
    x * Pi.single i (1 : R i) = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The coordinate idempotent `Pi.single i 1` is idempotent. -/
theorem isIdempotentElem_piSingle_one (i : ι) :
    IsIdempotentElem (Pi.single i (1 : R i) : ∀ j, R j) := by
  unfold IsIdempotentElem
  rw [piSingle_one_mul]
  simp

/-- The coordinate idempotent `Pi.single i 1` is central. -/
theorem piSingle_one_central (i : ι) (x : ∀ j, R j) :
    Pi.single i (1 : R i) * x = x * Pi.single i (1 : R i) := by
  rw [piSingle_one_mul, mul_piSingle_one]

theorem piSingle_one_ne_zero (i : ι) [Nontrivial (R i)] :
    (Pi.single i (1 : R i) : ∀ j, R j) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem piSingle_one_ne_one {i j : ι} (hij : j ≠ i) [Nontrivial (R j)] :
    (Pi.single i (1 : R i) : ∀ k, R k) ≠ 1 := by
  intro h
  have := congrFun h j
  rw [Pi.single_eq_of_ne hij, Pi.one_apply] at this
  exact zero_ne_one this

end PiSingle

/-! ## The standard two-fold witness -/

/-- A two-element index type in `Type u` — `MP5`/`MP6` quantify the index over `Type u`, so
`Fin 2` itself will not do. -/
abbrev PairIndex : Type u := ULift.{u} (Fin 2)

/-- `ℚ × ℚ` presented as a product over `PairIndex`: **the** counterexample ring for the whole
indecomposability family.  Both factors are fields, so every one of `P4`, `P23`, `P29`,
`P30`, `P38`, `P178` holds factorwise, while the coordinate idempotent `pairIdem` breaks all
six for the product. -/
abbrev PiPairWitness : Type u := ∀ _ : PairIndex.{u}, QWitness.{u}

/-- The coordinate idempotent `(1, 0)` of `PiPairWitness`. -/
def pairIdem : PiPairWitness.{u} := Pi.single (ULift.up 0) 1

theorem pairIdem_isIdempotentElem : IsIdempotentElem pairIdem.{u} :=
  isIdempotentElem_piSingle_one _

theorem pairIdem_central (x : PiPairWitness.{u}) : pairIdem.{u} * x = x * pairIdem.{u} :=
  piSingle_one_central _ x

theorem pairIdem_ne_zero : pairIdem.{u} ≠ 0 := piSingle_one_ne_zero _

theorem pairIdem_ne_one : pairIdem.{u} ≠ 1 :=
  piSingle_one_ne_one (i := ULift.up 0) (j := ULift.up 1) (by simp)

theorem not_isSimpleRing_piPairWitness : ¬ IsSimpleRing PiPairWitness.{u} :=
  not_isSimpleRing_of_central_idempotent pairIdem_isIdempotentElem pairIdem_central
    pairIdem_ne_zero pairIdem_ne_one

theorem not_isLocalRing_piPairWitness : ¬ IsLocalRing PiPairWitness.{u} :=
  not_isLocalRing_of_central_idempotent pairIdem_isIdempotentElem pairIdem_ne_zero pairIdem_ne_one

theorem not_isSimpleRing_quotient_jacobson_piPairWitness :
    ¬ IsSimpleRing (PiPairWitness.{u} ⧸ Ring.jacobson PiPairWitness.{u}) :=
  not_isSimpleRing_quotient_jacobson_of_central_idempotent pairIdem_isIdempotentElem
    pairIdem_central pairIdem_ne_zero pairIdem_ne_one

theorem not_exists_monolith_piPairWitness :
    ¬ ∃ I : TwoSidedIdeal PiPairWitness.{u}, I ≠ ⊥ ∧
      ∀ J : TwoSidedIdeal PiPairWitness.{u}, J ≠ ⊥ → I ≤ J :=
  not_exists_monolith_of_central_idempotent pairIdem_isIdempotentElem pairIdem_central
    pairIdem_ne_zero pairIdem_ne_one

/-- **The bulk `MP5` refuter.**  A property that holds of the field `QWitness` but fails for the
square `PiPairWitness` is not stable under finite products. -/
theorem not_MP5_of_qWitness_pair {P : RingProperty} (hwit : P.left QWitness.{u})
    (hfail : ¬ P.left PiPairWitness.{u}) : ¬ MP5.{u} P := by
  intro h
  dsimp [MP5] at h
  exact hfail (h (fun _ => QWitness.{u}) (fun _ => hwit))

/-- `MP6` is stronger than `MP5` (`MP5_of_MP6`), so refuting `MP5` refutes `MP6`. -/
theorem not_MP6_of_not_MP5 {P : RingProperty} (h : ¬ MP5.{u} P) : ¬ MP6.{u} P :=
  fun h6 => h (MP5_of_MP6 h6)

end DartLean
