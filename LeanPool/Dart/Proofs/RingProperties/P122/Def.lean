/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000122 -/

@[expose] public section

namespace DartLean

section Divisorial

variable {R : Type*} [CommRing R]

/-- An integral ideal `I` of a domain `R` is *divisorial* (a *`v`-ideal*) if `I = I_v`, where
`I_v = (I⁻¹)⁻¹` and `I⁻¹ = (R : I) = {y ∈ K | y·I ⊆ R}` is taken inside the fraction field `K`.

This is spelled here **without** mentioning `K`, by unwinding the definition. Write `y ∈ K` as
`a / b` with `a b : R`, `b ≠ 0` (possible since `K = Frac R`). Then

* `a / b ∈ I⁻¹  ↔  ∀ i ∈ I, (a/b)·i ∈ R  ↔  ∀ i ∈ I, b ∣ a * i`;
* for `x : R`, `x·(a/b) ∈ R  ↔  b ∣ x * a`.

Hence for `x : R`,

```
x ∈ I_v  ↔  ∀ a b : R, b ≠ 0 → (∀ i ∈ I, b ∣ a * i) → b ∣ x * a
```

and, since `I ⊆ R` forces `R ⊆ I⁻¹` and therefore `I_v = (I⁻¹)⁻¹ ⊆ R` (take `y = 1`), the
inclusion `I_v ⊆ I` is exactly the condition below. The reverse inclusion `I ⊆ I_v` is automatic,
so this single implication says `I = I_v`.

Doing it this way avoids `FractionalIdeal R⁰ (FractionRing R)` entirely. Mathlib does have
`FractionalIdeal` with an `Inv` instance (`I⁻¹ = 1 / I`, `Mathlib/RingTheory/FractionalIdeal/
Inverse.lean`), but it has no `divisorial`/`v`-ideal notion, no `I⁻¹⁻¹`-closure API, and — the
decisive point for `well_defined` — no lemma saying that the transport
`FractionalIdeal.ringEquivOfRingEquiv` along a ring isomorphism of the *base* commutes with `1 / ·`
or is an order isomorphism. `FractionalIdeal.dual` (`Mathlib/RingTheory/DedekindDomain/
Different.lean`) is the unrelated trace-form dual, not this one.

**Caveat at `I = ⊥`.** Classically the `v`-operation is only defined on *nonzero* fractional
ideals, and the formula above reproduces the set-theoretic `(⊥⁻¹)⁻¹` faithfully: for `R` not a
field it gives `⊥` (so `⊥` is divisorial), and for `R` a field it gives all of `R` (so `⊥` is
*not*). Mathlib's `FractionalIdeal` instead stipulates `(0)⁻¹ = 0`. To keep this irrelevant, the
chain condition below is imposed on *nonzero* divisorial ideals only; since `⊥` is the least
ideal it can occur at most once at the bottom of an ascending chain, so ACC on the nonzero
divisorial ideals is equivalent to ACC on all of them under either convention. -/
def IsDivisorialIdeal (I : Ideal R) : Prop :=
  ∀ x : R, (∀ a b : R, b ≠ 0 → (∀ i ∈ I, b ∣ a * i) → b ∣ x * a) → x ∈ I

variable {S : Type*} [CommRing S]

theorem isDivisorialIdeal_map (φ : R ≃+* S) {I : Ideal R} (h : IsDivisorialIdeal I) :
    IsDivisorialIdeal (Ideal.map (φ : R →+* S) I) := by
  have hmem : ∀ y : S, y ∈ Ideal.map (φ : R →+* S) I ↔ φ.symm y ∈ I := by
    intro y
    constructor
    · intro hy
      have : (φ.symm : S →+* R) y ∈ Ideal.map (φ.symm : S →+* R) (Ideal.map (φ : R →+* S) I) :=
        Ideal.mem_map_of_mem _ hy
      rwa [Ideal.map_map, show ((φ.symm : S →+* R).comp (φ : R →+* S)) = RingHom.id R from
        RingHom.ext fun _ ↦ by simp, Ideal.map_id] at this
    · intro hy
      have := Ideal.mem_map_of_mem (φ : R →+* S) hy
      simpa using this
  intro x hx
  rw [hmem]
  refine h _ fun a b hb hdvd ↦ ?_
  -- Transport the divisibility hypothesis to `S`, apply `hx`, and pull the conclusion back.
  have hdvdS : ∀ j ∈ Ideal.map (φ : R →+* S) I, φ b ∣ φ a * j := by
    intro j hj
    rw [hmem] at hj
    have := map_dvd (φ : R →+* S) (hdvd _ hj)
    simpa using this
  have hbS : φ b ≠ 0 := by simpa using hb
  have hconc := hx (φ a) (φ b) hbS hdvdS
  have := map_dvd (φ.symm : S →+* R) hconc
  simpa using this

end Divisorial

/-- DART `PROP_000122`, "Mori domain": *a domain satisfying the ACC on integral divisorial
ideals*.

The two clauses are `IsDomain R` and well-foundedness of `>` on the nonzero divisorial ideals
of `R` (the `WellFoundedGT`-on-a-subtype spelling of ACC already used by `P88`). See
`DartLean.IsDivisorialIdeal` above for how "divisorial" is expressed without leaving `R`, and
for why the chain condition is restricted to nonzero ideals.

DART records `commutative_only = true` and `symmetric = true`, so commutativity is wrapped
existentially via `IsMulCommutative.instCommRing` and `symmetric` comes from
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P122 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
  (fun {R S} _ _ φ ⟨hdom, hwf⟩ ↦ by
    refine ⟨φ.isDomain_iff.mp hdom, ?_⟩
    -- `Ideal.map φ` restricts to an order isomorphism of the nonzero divisorial ideals.
    have hneRS : ∀ {I : Ideal R}, I ≠ ⊥ → Ideal.map (φ : R →+* S) I ≠ ⊥ := fun hI hc =>
      hI ((Ideal.map_eq_bot_iff_of_injective (f := (φ : R →+* S)) φ.injective).mp hc)
    have hneSR : ∀ {J : Ideal S}, J ≠ ⊥ → Ideal.map (φ.symm : S →+* R) J ≠ ⊥ := fun hJ hc =>
      hJ ((Ideal.map_eq_bot_iff_of_injective (f := (φ.symm : S →+* R)) φ.symm.injective).mp hc)
    let e : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} ≃
        {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J} :=
      { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val,
          hneRS I.property.1, isDivisorialIdeal_map φ I.property.2⟩
        invFun := fun J => ⟨Ideal.map (φ.symm : S →+* R) J.val,
          hneSR J.property.1, isDivisorialIdeal_map φ.symm J.property.2⟩
        left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
        right_inv := fun J => Subtype.ext (by
          have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
          rwa [RingEquiv.symm_symm] at h1) }
    have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
    have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
    let eOrd : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} ≃o
        {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J} := e.toOrderIso hmonoFwd hmonoBwd
    have embed : (fun (x y : {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J}) => y < x) ↪r
        (fun (x y : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) => y < x) :=
      ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
        simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact eOrd.symm.lt_iff_lt⟩
    exact RelEmbedding.wellFounded' embed)

section

universe v w

theorem P122_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    WellFoundedGT {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J} := by
  have hneRS : ∀ {I : Ideal R}, I ≠ ⊥ → Ideal.map (φ : R →+* S) I ≠ ⊥ := fun hI hc =>
    hI ((Ideal.map_eq_bot_iff_of_injective (f := (φ : R →+* S)) φ.injective).mp hc)
  have hneSR : ∀ {J : Ideal S}, J ≠ ⊥ → Ideal.map (φ.symm : S →+* R) J ≠ ⊥ := fun hJ hc =>
    hJ ((Ideal.map_eq_bot_iff_of_injective (f := (φ.symm : S →+* R)) φ.symm.injective).mp hc)
  let e : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} ≃
      {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J} :=
    { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val,
        hneRS I.property.1, isDivisorialIdeal_map φ I.property.2⟩
      invFun := fun J => ⟨Ideal.map (φ.symm : S →+* R) J.val,
        hneSR J.property.1, isDivisorialIdeal_map φ.symm J.property.2⟩
      left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
      right_inv := fun J => Subtype.ext (by
        have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
        rwa [RingEquiv.symm_symm] at h1) }
  have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
  have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
  let eOrd : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} ≃o
      {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J} := e.toOrderIso hmonoFwd hmonoBwd
  have embed : (fun (x y : {J : Ideal S // J ≠ ⊥ ∧ IsDivisorialIdeal J}) => y < x) ↪r
      (fun (x y : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) => y < x) :=
    ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
      simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
      exact eOrd.symm.lt_iff_lt⟩
  exact RelEmbedding.wellFounded' embed

theorem P122.ulift_iff : RingPropertyULifts.{v, w} P122 P122 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hwf⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom, P122_transfer ULift.ringEquiv hwf⟩
  · rintro ⟨hcomm, hdom, hwf⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ULift.ringEquiv.symm.isDomain_iff.mp hdom,
      P122_transfer ULift.ringEquiv.symm hwf⟩

end

end DartLean
