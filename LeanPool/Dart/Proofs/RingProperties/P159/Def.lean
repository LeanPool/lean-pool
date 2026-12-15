/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000159 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000159`, "arithmetical".

DART's definition reads: "`R` is commutative and the localization at each maximal ideal is
a uniserial ring. (This is known to be equivalent to `R` being a commutative distributive
ring.)"

**We formalize the second, equivalent characterization that DART itself supplies**: `R` is
commutative and its ideal lattice is distributive. This is the classical definition of an
arithmetical ring (Fuchs), and the equivalence with "locally uniserial" is Jensen's theorem
(C. U. Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. 17 (1966), 115–123).

That equivalence **is** verified, in `DartLean/Slop/Distributive/Arithmetical.lean`:
`DartLean.P159_iff_commRing` states

```
P159 R ↔ ∀ (m : Ideal R) [m.IsMaximal], P76.left (Localization.AtPrime m)
```

for a `CommRing R` (with `P159_iff` the `Ring`-level form), so a downstream consumer may use
either DART's localization definition or the distributive-lattice one interchangeably.

The distributive form is nevertheless the one taken as the definition here, because it is what
makes `well_defined` cheap: it needs only `RingEquiv.idealComapOrderIso`, exactly `P104`'s proof.
Transporting the localization form directly along `φ : R ≃+* S` would need, for each maximal
ideal `m`, the ring equivalence `Localization.AtPrime m ≃+* Localization.AtPrime (m.map φ)` (via
`IsLocalization.ringEquivOfRingEquiv` plus an `Ideal.primeCompl`-transport lemma that Mathlib
does not currently package); with the equivalence above it instead comes for free.

Only the `⊓`-over-`⊔` law is stated; in any lattice it is equivalent to the dual law, so this
single identity does say the ideal lattice is distributive (cf. `P104`).

DART records `commutative_only = true` and `symmetric = true`, so commutativity is wrapped
existentially and `SymmetricRingProperty.ofIsMulCommutative` supplies `symmetric`. -/
@[dart_property]
def P159 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K))
  (fun {R S} _ _ φ h I J K ↦ by
    have e := φ.idealComapOrderIso
    apply e.injective
    simp only [map_inf, map_sup]
    exact h (e I) (e J) (e K))

section

universe v w

/-- Heterogeneous transfer of `P159`'s predicate (distributive ideal lattice) along a ring
isomorphism of commutative rings. -/
theorem P159.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) :
    ∀ I J K : Ideal S, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  intro I J K
  have e := φ.idealComapOrderIso
  apply e.injective
  simp only [map_inf, map_sup]
  exact h (e I) (e J) (e K)

/-- Heterogeneous transfer of the *wrapped* `P159` predicate (i.e. `P159 R` itself, existential
commutativity witness included) along a ring isomorphism. Useful for downstream properties (e.g.
`P175`) that reference `P159 R` directly rather than its unwrapped distributive-lattice
predicate. -/
theorem P159.wrapped_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : P159 R) :
    P159 S := by
  obtain ⟨hc, hp⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have hcS : IsMulCommutative S := φ.toMulEquiv.surjective.isMulCommutative
  let : CommRing S := IsMulCommutative.instCommRing
  exact ⟨hcS, P159.of_ringEquiv φ hp⟩

/-- `P159` is invariant under `ULift`. -/
theorem P159.ulift_iff : RingPropertyULifts.{v, w} P159 P159 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P159.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P159.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
