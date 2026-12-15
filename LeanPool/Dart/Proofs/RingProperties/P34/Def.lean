/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Database of Ring Theory property 000034 -/

@[expose] public section

namespace DartLean

/-- `Minimal` transports along an order isomorphism matching up the two predicates. -/
theorem minimal_orderIso_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {p : α → Prop} {q : β → Prop} (hpq : ∀ x, p x ↔ q (e x)) (x : α) :
    Minimal p x ↔ Minimal q (e x) := by
  refine ⟨fun hx => ⟨(hpq x).mp hx.1, fun z hz hzx => ?_⟩,
    fun hx => ⟨(hpq x).mpr hx.1, fun y hy hyx => e.le_iff_le.mp (hx.2 ((hpq y).mp hy) ?_)⟩⟩
  · have hz' : p (e.symm z) := (hpq _).mpr (by rwa [e.apply_symm_apply])
    have hzx' : e.symm z ≤ x := by rw [← e.le_iff_le, e.apply_symm_apply]; exact hzx
    simpa using e.le_iff_le.mpr (hx.2 hz' hzx')
  · exact e.le_iff_le.mpr hyx

section Defs

variable {R : Type*} [Ring R]

/-- A two-sided ideal `P` of a (possibly noncommutative) ring `R` is *prime* if `P ≠ ⊤` and
for all two-sided ideals `A`, `B` with `A * B ⊆ P` we have `A ⊆ P` or `B ⊆ P`.

Mathlib's `TwoSidedIdeal` has no multiplication, so we use the standard equivalent
elementwise characterization: `P` is prime iff `P ≠ ⊤` and for all `a b : R`,
`a * R * b ⊆ P → a ∈ P ∨ b ∈ P` (Lam, *A First Course in Noncommutative Rings*,
Theorem 10.2: for a two-sided ideal `P ⊊ R` of a unital ring, the ideal-product
condition and this elementwise condition are equivalent).

**This is not Mathlib's `Ideal.IsPrime`.** `Ideal.IsPrime P` is `P ≠ ⊤` together with
`a * b ∈ P → a ∈ P ∨ b ∈ P`, i.e. *completely* prime; over a noncommutative ring that is
strictly stronger than primeness (a matrix ring `Mₙ(k)` has `⊥` prime but not completely
prime). Completely prime is exactly the *conclusion* of `PROP_000034`, and that is where
`Ideal.IsPrime` is used below — so `IsPrimeIdeal` here is the only notion this file has to
define by hand. -/
def IsPrimeIdeal (P : TwoSidedIdeal R) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

/-- Minimal primes need no definition of their own: they are `Minimal IsPrimeIdeal`, i.e.
prime and minimal for `≤` among prime two-sided ideals. -/
example (P : TwoSidedIdeal R) :
    Minimal IsPrimeIdeal P ↔ IsPrimeIdeal P ∧ ∀ Q, IsPrimeIdeal Q → Q ≤ P → P ≤ Q :=
  Iff.rfl

end Defs

section Membership

variable {R : Type*} [Ring R] (P : TwoSidedIdeal R)

theorem asIdeal_ne_top_iff : P.asIdeal ≠ ⊤ ↔ P ≠ ⊤ := by
  simp [Ideal.eq_top_iff_one, ← TwoSidedIdeal.one_mem_iff, TwoSidedIdeal.mem_asIdeal]

theorem op_ne_top_iff : P.op ≠ ⊤ ↔ P ≠ ⊤ := by
  simp only [ne_eq, ← TwoSidedIdeal.one_mem_iff, not_iff_not]
  simp

end Membership

section Transfer

variable {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {P : TwoSidedIdeal R}
  {Q : TwoSidedIdeal S} (h : ∀ x : R, x ∈ P ↔ φ x ∈ Q)
include h

theorem ne_top_congr : P ≠ ⊤ ↔ Q ≠ ⊤ := by
  simp only [← TwoSidedIdeal.one_mem_iff, ne_eq, not_iff_not]
  simpa using h 1

/-- Primeness is an elementwise condition, hence transported by any ring isomorphism. -/
theorem isPrimeIdeal_congr : IsPrimeIdeal P ↔ IsPrimeIdeal Q := by
  refine and_congr (ne_top_congr φ h) ⟨fun hP a b hab => ?_, fun hQ a b hab => ?_⟩
  · have key : ∀ r : R, φ.symm a * r * φ.symm b ∈ P := fun r =>
      (h _).mpr (by simpa using hab (φ r))
    simpa [h] using hP _ _ key
  · have key : ∀ s : S, φ a * s * φ b ∈ Q := fun s => by
      simpa using (h _).mp (hab (φ.symm s))
    simpa [← h] using hQ _ _ key

/-- Complete primeness transports as an `Ideal.comap` along `φ` (resp. `φ.symm`). -/
theorem isPrime_asIdeal_congr : P.asIdeal.IsPrime ↔ Q.asIdeal.IsPrime := by
  have h1 : P.asIdeal = Q.asIdeal.comap (φ : R →+* S) := by
    ext x
    simp only [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, RingHom.coe_coe]
    exact h x
  have h2 : Q.asIdeal = P.asIdeal.comap (φ.symm : S →+* R) := by
    ext y
    simp only [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, RingHom.coe_coe]
    rw [h (φ.symm y), φ.apply_symm_apply]
  exact ⟨fun hp => by rw [h2]; exact hp.comap _, fun hq => by rw [h1]; exact hq.comap _⟩

end Transfer

section Op

variable {R : Type*} [Ring R] (P : TwoSidedIdeal R)

/-- In `Rᵐᵒᵖ` the product `a * r * b` unfolds to `b * r * a` back in `R`, so the prime condition
for `P.op` is the prime condition for `P` with the two elements interchanged. -/
theorem isPrimeIdeal_op : IsPrimeIdeal P.op ↔ IsPrimeIdeal P := by
  refine and_congr (op_ne_top_iff P) ⟨fun hP a b hab => ?_, fun hP a b hab => ?_⟩
  · have key : ∀ s : Rᵐᵒᵖ, MulOpposite.op b * s * MulOpposite.op a ∈ P.op := fun s => by
      simpa [mul_assoc] using hab s.unop
    simpa using (hP _ _ key).symm
  · have key : ∀ r : R, b.unop * r * a.unop ∈ P := fun r => by
      simpa [mul_assoc] using hab (MulOpposite.op r)
    simpa using (hP _ _ key).symm

/-- Complete primeness likewise, with the two elements interchanged. -/
theorem isPrime_asIdeal_op : P.op.asIdeal.IsPrime ↔ P.asIdeal.IsPrime := by
  have hmem : ∀ x : Rᵐᵒᵖ, x ∈ P.op.asIdeal ↔ x.unop ∈ P.asIdeal := fun x => by
    simp [TwoSidedIdeal.mem_asIdeal]
  have htop : P.op.asIdeal ≠ ⊤ ↔ P.asIdeal ≠ ⊤ := by
    rw [asIdeal_ne_top_iff, asIdeal_ne_top_iff, op_ne_top_iff]
  refine ⟨fun hp => ⟨htop.mp hp.ne_top, fun {a b} hab => ?_⟩,
    fun hp => ⟨htop.mpr hp.ne_top, fun {a b} hab => ?_⟩⟩
  · have hab' : MulOpposite.op b * MulOpposite.op a ∈ P.op.asIdeal :=
      (hmem _).mpr (by simpa using hab)
    simpa using (hp.mem_or_mem hab').symm
  · have hab' : b.unop * a.unop ∈ P.asIdeal := by simpa using (hmem _).mp hab
    simpa [hmem] using (hp.mem_or_mem hab').symm

end Op

/-- DART `PROP_000034`, "2-primal": all minimal prime ideals are completely prime.

Minimal primes are `Minimal IsPrimeIdeal` and "completely prime" is Mathlib's `Ideal.IsPrime`
on the underlying left ideal `P.asIdeal` (which carries an `IsTwoSided` instance), so the only
notion defined here is `IsPrimeIdeal` — see its docstring for why `Ideal.IsPrime` cannot serve
as the *hypothesis* too. Note that `Ideal.IsPrime` bundles `P ≠ ⊤`, which is automatic for a
minimal prime, so this matches DART's definition exactly.

DART records `symmetric = true`, which is correct and visible directly in the formulation:
two-sided ideals of `R` and of `Rᵐᵒᵖ` correspond via the order isomorphism
`TwoSidedIdeal.opOrderIso`, and both the prime condition `a * R * b ⊆ P` and the
completely-prime condition `a * b ∈ P` are carried to themselves with the two elements
swapped.

**Citation (DaRT records `citation: []` for `PROP_000034`; this is the reference it wants).**
G. Shin, *Prime ideals and sheaf representation of a pseudo symmetric ring*, Trans. Amer. Math.
Soc. **184** (1973) 43–60, Proposition 1.11, p. 47: for any ring `R`, "the prime radical coincides
with the set of all nilpotent elements of `R`" ↔ "every minimal prime ideal is completely prime".
The right-hand condition is exactly the `toPred` below, so Shin's proposition is what connects
DaRT's minimal-primes wording of 2-primal to the radical-theoretic one used everywhere else in the
literature.  The (b) ⟹ (a) half is formalized as `T100030`
(`DartLean/Slop/RingTheorems/T100030.lean`); `T147` (`P34 → P33`) is the corollary that the
nilpotents then form an ideal. -/
@[dart_property]
def P34 : SymmetricRingProperty where
  toPred R := ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → P.asIdeal.IsPrime
  well_defined {R S} _ _ φ h P hP := by
    have hmem : ∀ (X : TwoSidedIdeal R) (x : R), x ∈ X ↔ φ x ∈ φ.mapTwoSidedIdeal X :=
      fun X x => by
        simp [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
    have hmap : φ.mapTwoSidedIdeal (P.comap (φ : R →+* S)) = P := by
      ext x
      simp [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
    have hmin : Minimal IsPrimeIdeal (P.comap (φ : R →+* S)) :=
      (minimal_orderIso_iff φ.mapTwoSidedIdeal
        (fun X => isPrimeIdeal_congr φ (hmem X)) _).mpr (by rwa [hmap])
    have hres := (isPrime_asIdeal_congr φ (hmem _)).mp (h _ hmin)
    rwa [hmap] at hres
  symmetric {R} _ h P hP := by
    have hopunop : P.unop.op = P := by ext x; simp
    have hmin : Minimal IsPrimeIdeal P.unop :=
      (minimal_orderIso_iff TwoSidedIdeal.opOrderIso
        (fun X => (isPrimeIdeal_op X).symm) _).mpr (by simpa [hopunop] using hP)
    have hres := (isPrime_asIdeal_op P.unop).mpr (h _ hmin)
    rwa [hopunop] at hres

section

universe v w

private theorem P34.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → P.asIdeal.IsPrime) :
    ∀ P : TwoSidedIdeal S, Minimal IsPrimeIdeal P → P.asIdeal.IsPrime := by
  intro P hP
  have hmem : ∀ (X : TwoSidedIdeal R) (x : R), x ∈ X ↔ φ x ∈ φ.mapTwoSidedIdeal X :=
    fun X x => by
      simp [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
  have hmap : φ.mapTwoSidedIdeal (P.comap (φ : R →+* S)) = P := by
    ext x
    simp [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
  have hmin : Minimal IsPrimeIdeal (P.comap (φ : R →+* S)) :=
    (minimal_orderIso_iff φ.mapTwoSidedIdeal
      (fun X => isPrimeIdeal_congr φ (hmem X)) _).mpr (by rwa [hmap])
  have hres := (isPrime_asIdeal_congr φ (hmem _)).mp (h _ hmin)
  rwa [hmap] at hres

/-- `P34` is invariant under `ULift`. -/
theorem P34.ulift_iff : RingPropertyULifts.{v, w} P34 P34 := fun {R : Type v} [Ring R] =>
  ⟨P34.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P34.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
