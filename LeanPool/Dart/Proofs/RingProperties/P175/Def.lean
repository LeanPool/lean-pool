/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P159.Def
public import LeanPool.Dart.Proofs.RingProperties.P166.Def

/-! # Database of Ring Theory property 000175 -/

@[expose] public section

universe u

namespace DartLean

/-- DART `PROP_000175`, "?-ring".

DART's definition: "`R` is 1) arithmetical; 2) has a unique, nonzero, minimal prime ideal `P`
that is uniserial as an `R` module; 3) `R/P` is an h-local domain; 4) `R` is not local."

Formalization choices:

* **(1)** is `P159` (arithmetical, in its distributive-ideal-lattice formulation — see that
  file's docstring).
* **(2)** "unique minimal prime `P`" is stated as `P.IsPrime ∧ ∀ Q, Q.IsPrime → P ≤ Q`:
  a prime contained in every prime is automatically *the* minimal prime and automatically
  unique (two such are `≤` each other), so no separate `∃!` clause is needed.
  "`P` is uniserial as an `R` module" is stated as "the ideals of `R` contained in `P` are
  linearly ordered". This is equivalent to the literal "the `R`-submodules of `↥P` are
  linearly ordered": `Submodule.MapSubtype.relIso` is an order isomorphism
  `Submodule R ↥P ≃o {q : Submodule R R // q ≤ P}`, i.e. between the submodule lattice of
  `↥P` and the interval `[⊥, P]` of `Ideal R = Submodule R R`. The ideal-lattice form is used
  because it transports along `RingEquiv.idealComapOrderIso` directly, whereas transporting
  `Submodule R ↥P` along a ring isomorphism needs semilinear-submodule machinery.
* **(3)** is `IsDomain (R ⧸ P) ∧ IsHLocal (R ⧸ P)` (see `P166`).
* **(4)** is `¬ IsLocalRing R`, i.e. the negation of `P23`'s predicate; transport uses
  `P23.well_defined` in the contrapositive direction.

DART records `commutative_only = true` and `symmetric = true`. -/
@[dart_property]
def P175 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ P159 R ∧
    (∃ P : Ideal R, P ≠ ⊥ ∧ P.IsPrime ∧ (∀ Q : Ideal R, Q.IsPrime → P ≤ Q) ∧
      (∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) ∧
      IsDomain (R ⧸ P) ∧ IsHLocal (R ⧸ P)) ∧
    ¬ IsLocalRing R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨harith, ⟨P, hP0, hPprime, hPmin, hPuni, hPdom, hPhl⟩, hnl⟩ := h
    set e := φ.idealComapOrderIso with he
    have hprime := idealComapOrderIso_isPrime_iff φ
    have hbot : ∀ J : Ideal S, e J = ⊥ ↔ J = ⊥ := fun J => _root_.map_eq_bot_iff e (a := J)
    rw [← he] at hprime
    have heP : e (e.symm P) = P := e.apply_symm_apply P
    have hQeq : e.symm P = P.map (φ : R →+* S) := rfl
    have ψ : (R ⧸ P) ≃+* (S ⧸ e.symm P) := Ideal.quotientEquiv P (e.symm P) φ hQeq
    refine ⟨P159.well_defined φ harith, ⟨e.symm P, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun hc => hnl (P23.well_defined φ.symm hc)⟩
    · exact fun hc => hP0 (heP ▸ (hbot _).mpr hc)
    · rw [← hprime (e.symm P), heP]; exact hPprime
    · intro Q hQ
      rw [← e.le_iff_le, heP]
      exact hPmin (e Q) ((hprime Q).mpr hQ)
    · intro I J hI hJ
      have hI' : e I ≤ P := heP ▸ e.le_iff_le.mpr hI
      have hJ' : e J ≤ P := heP ▸ e.le_iff_le.mpr hJ
      rcases hPuni (e I) (e J) hI' hJ' with hle | hle
      · exact Or.inl (e.le_iff_le.mp hle)
      · exact Or.inr (e.le_iff_le.mp hle)
    · exact ψ.isDomain_iff.mp hPdom
    · exact IsHLocal.of_ringEquiv' ψ hPhl)

section

universe v w

/-- Heterogeneous transfer of `P175`'s predicate along a ring isomorphism of commutative
rings (same argument as `P175.well_defined`, without pinning `R` and `S` to a shared
universe). -/
theorem P175.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : P159 R ∧
      (∃ P : Ideal R, P ≠ ⊥ ∧ P.IsPrime ∧ (∀ Q : Ideal R, Q.IsPrime → P ≤ Q) ∧
        (∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) ∧
        IsDomain (R ⧸ P) ∧ IsHLocal (R ⧸ P)) ∧
      ¬ IsLocalRing R) :
    P159 S ∧
      (∃ P : Ideal S, P ≠ ⊥ ∧ P.IsPrime ∧ (∀ Q : Ideal S, Q.IsPrime → P ≤ Q) ∧
        (∀ I J : Ideal S, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) ∧
        IsDomain (S ⧸ P) ∧ IsHLocal (S ⧸ P)) ∧
      ¬ IsLocalRing S := by
  obtain ⟨harith, ⟨P, hP0, hPprime, hPmin, hPuni, hPdom, hPhl⟩, hnl⟩ := h
  set e := φ.idealComapOrderIso with he
  have hprime := DartLean.idealComapOrderIso_isPrime_iff φ
  have hbot : ∀ J : Ideal S, e J = ⊥ ↔ J = ⊥ := fun J => _root_.map_eq_bot_iff e (a := J)
  rw [← he] at hprime
  have heP : e (e.symm P) = P := e.apply_symm_apply P
  have hQeq : e.symm P = P.map (φ : R →+* S) := rfl
  have ψ : (R ⧸ P) ≃+* (S ⧸ e.symm P) := Ideal.quotientEquiv P (e.symm P) φ hQeq
  refine ⟨P159.wrapped_of_ringEquiv φ harith, ⟨e.symm P, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun hc => hnl (letI := hc; φ.symm.isLocalRing)⟩
  · exact fun hc => hP0 (heP ▸ (hbot _).mpr hc)
  · rw [← hprime (e.symm P), heP]; exact hPprime
  · intro Q hQ
    rw [← e.le_iff_le, heP]
    exact hPmin (e Q) ((hprime Q).mpr hQ)
  · intro I J hI hJ
    have hI' : e I ≤ P := heP ▸ e.le_iff_le.mpr hI
    have hJ' : e J ≤ P := heP ▸ e.le_iff_le.mpr hJ
    rcases hPuni (e I) (e J) hI' hJ' with hle | hle
    · exact Or.inl (e.le_iff_le.mp hle)
    · exact Or.inr (e.le_iff_le.mp hle)
  · exact ψ.isDomain_iff.mp hPdom
  · exact IsHLocal.of_ringEquiv' ψ hPhl

/-- `P175` is invariant under `ULift`. -/
theorem P175.ulift_iff : RingPropertyULifts.{v, w} P175 P175 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P175.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P175.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
