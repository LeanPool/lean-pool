/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000166 -/

@[expose] public section

universe u

namespace DartLean

/-- The "h-local" chain condition on the maximal spectrum, extracted from DART's definition of
an *h-local domain* (`PROP_000166`):

* every nontrivial ideal (`≠ ⊥`, `≠ ⊤`) is contained in only finitely many maximal ideals;
* every nonzero prime ideal is contained in a *unique* maximal ideal.

Stated for an arbitrary `Ring R` (`Ideal R` is Mathlib's left-ideal lattice); it is only ever
used below under an ambient commutativity assumption. -/
def IsHLocal (R : Type u) [Ring R] : Prop :=
  (∀ I : Ideal R, I ≠ ⊥ → I ≠ ⊤ → {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite) ∧
  (∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃! m : Ideal R, m.IsMaximal ∧ P ≤ m)

/-- A maximal ideal is proper, so no maximal ideal contains `⊤`. -/
theorem setOf_isMaximal_top_le (R : Type u) [Ring R] :
    {m : Ideal R | m.IsMaximal ∧ (⊤ : Ideal R) ≤ m} = ∅ := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hm hle ↦ hm.ne_top (top_le_iff.mp hle)

/-- DART phrases the first clause as "every *nontrivial* ideal", which `IsHLocal` reads as
`I ≠ ⊥` **and** `I ≠ ⊤`; the literature (Matlis 1964; Brandal, *On h-local integral domains*,
who states it as "every non-zero element lies in only finitely many maximal ideals") says
"every *nonzero* ideal". The two readings agree: the `I = ⊤` instance is vacuous, since the
set of maximal ideals containing `⊤` is empty (`setOf_isMaximal_top_le`). -/
theorem isHLocal_iff (R : Type u) [Ring R] :
    IsHLocal R ↔
      (∀ I : Ideal R, I ≠ ⊥ → {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite) ∧
      (∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃! m : Ideal R, m.IsMaximal ∧ P ≤ m) := by
  refine and_congr_left' ⟨fun h I hI ↦ ?_, fun h I hI _ ↦ h I hI⟩
  by_cases htop : I = ⊤
  · subst htop; rw [setOf_isMaximal_top_le]; exact Set.finite_empty
  · exact h I hI htop

/-- The literature form of the finiteness clause: *every* nonzero ideal, `⊤` included. -/
theorem IsHLocal.finite_maximal {R : Type u} [Ring R] (h : IsHLocal R) (I : Ideal R)
    (hI : I ≠ ⊥) : {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite :=
  ((isHLocal_iff R).mp h).1 I hI

section Transfer

variable {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)

/-- `RingEquiv.idealComapOrderIso` preserves maximality (it is an order isomorphism, and
maximal ideals are exactly the coatoms of the ideal lattice). -/
theorem idealComapOrderIso_isMaximal_iff (J : Ideal S) :
    (φ.idealComapOrderIso J).IsMaximal ↔ J.IsMaximal := by
  rw [Ideal.isMaximal_def, Ideal.isMaximal_def]
  exact φ.idealComapOrderIso.isCoatom_iff J

/-- `RingEquiv.idealComapOrderIso` preserves primeness. -/
theorem idealComapOrderIso_isPrime_iff (J : Ideal S) :
    (φ.idealComapOrderIso J).IsPrime ↔ J.IsPrime := by
  have hcc : (φ.idealComapOrderIso J).comap (φ.symm : S →+* R) = J := by
    have hej : φ.idealComapOrderIso J = J.comap (φ : R →+* S) := rfl
    rw [hej, Ideal.comap_comap]; simp
  refine ⟨fun hJ => ?_, fun hJ => hJ.comap (φ : R →+* S)⟩
  have h2 := hJ.comap (φ.symm : S →+* R)
  rwa [hcc] at h2

end Transfer

/-- `IsHLocal` transfers along a ring isomorphism (`R` and `S` need not share a universe), via the
induced order isomorphism `RingEquiv.idealComapOrderIso : Ideal S ≃o Ideal R`, which preserves
`⊥`, `⊤`, maximality (coatoms) and primeness. -/
theorem IsHLocal.of_ringEquiv' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsHLocal R) : IsHLocal S := by
  set e := φ.idealComapOrderIso with he
  have hmax := idealComapOrderIso_isMaximal_iff φ
  have hprime := idealComapOrderIso_isPrime_iff φ
  rw [← he] at hmax hprime
  have hbot : ∀ J : Ideal S, e J = ⊥ ↔ J = ⊥ := fun _ => map_eq_bot_iff e
  have htop : ∀ J : Ideal S, e J = ⊤ ↔ J = ⊤ := fun _ => map_eq_top_iff e
  constructor
  · intro I hI hI'
    have hfin := h.1 (e I) (fun hc => hI ((hbot I).mp hc)) (fun hc => hI' ((htop I).mp hc))
    have hset : {m : Ideal S | m.IsMaximal ∧ I ≤ m}
        = e ⁻¹' {n : Ideal R | n.IsMaximal ∧ e I ≤ n} := by
      ext m
      exact ⟨fun hm => ⟨(hmax m).mpr hm.1, e.le_iff_le.mpr hm.2⟩,
        fun hm => ⟨(hmax m).mp hm.1, e.le_iff_le.mp hm.2⟩⟩
    rw [hset]
    exact hfin.preimage (Set.injOn_of_injective e.injective)
  · intro P hP hP0
    obtain ⟨n, ⟨hnmax, hnle⟩, hnuniq⟩ :=
      h.2 (e P) ((hprime P).mpr hP) (fun hc => hP0 ((hbot P).mp hc))
    refine ⟨e.symm n, ⟨?_, ?_⟩, ?_⟩
    · rw [← hmax (e.symm n), e.apply_symm_apply]; exact hnmax
    · rw [← e.le_iff_le, e.apply_symm_apply]; exact hnle
    · rintro m ⟨hmmax, hmle⟩
      have : e m = n := hnuniq _ ⟨(hmax m).mpr hmmax, e.le_iff_le.mpr hmle⟩
      rw [← this, e.symm_apply_apply]

/-- DART `PROP_000166`, "`h`-local domain".

DART's definition: "A commutative domain `R` for which every nontrivial ideal is contained in
finitely many maximal ideals, and every nonzero prime is contained in a unique maximal ideal."

The domain half is `P8`'s predicate (`IsDomain`); the chain condition is `IsHLocal`.
Commutativity is wrapped existentially since DART records `commutative_only = true`, and
`symmetric = true` is supplied by `SymmetricRingProperty.ofIsMulCommutative`. -/
@[dart_property]
def P166 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ IsHLocal R)
  (fun φ ⟨hdom, hhl⟩ ↦ ⟨φ.isDomain_iff.mp hdom, hhl.of_ringEquiv' φ⟩)

section

universe v w

/-- Heterogeneous transfer of `P166`'s predicate along a ring isomorphism of commutative
rings. -/
theorem P166.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsDomain R ∧ IsHLocal R) : IsDomain S ∧ IsHLocal S :=
  ⟨φ.isDomain_iff.mp h.1, h.2.of_ringEquiv' φ⟩

/-- `P166` is invariant under `ULift`. -/
theorem P166.ulift_iff : RingPropertyULifts.{v, w} P166 P166 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P166.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P166.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
