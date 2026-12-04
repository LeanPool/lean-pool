/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Database of Ring Theory property 000143 -/

@[expose] public section

namespace DartLean

/-- DART's "complete local": a commutative local ring in which the canonical map into the
completion at the maximal ideal is an isomorphism, i.e. `IsAdicComplete (maximalIdeal R) R`. -/
@[dart_property]
def P143 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ hloc : IsLocalRing R, letI := hloc; IsAdicComplete (IsLocalRing.maximalIdeal R) R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hloc, hcomplete⟩ := h
    have hlocS : IsLocalRing S := RingEquiv.isLocalRing φ
    refine ⟨hlocS, ?_⟩
    set I := IsLocalRing.maximalIdeal R with hI
    set J := IsLocalRing.maximalIdeal S with hJ
    have hJeq : Ideal.map (φ : R →+* S) I = J :=
      IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv φ)
    have hmem : ∀ n (x : R), x ∈ I ^ n ↔ φ x ∈ J ^ n := by
      intro n x
      rw [← hJeq, ← Ideal.map_pow]
      refine ⟨fun hx => Ideal.mem_map_of_mem _ hx, fun hx => ?_⟩
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hx
      rwa [← φ.injective hyx]
    have hmemTop : ∀ n (x : R), x ∈ (I ^ n • (⊤ : Submodule R R)) ↔
        φ x ∈ (J ^ n • (⊤ : Submodule S S)) := by
      intro n x
      simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
      exact hmem n x
    have hSMod : ∀ n (x y : R), x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔
        φ x ≡ φ y [SMOD (J ^ n • ⊤ : Submodule S S)] := by
      intro n x y
      rw [SModEq.sub_mem, SModEq.sub_mem, ← map_sub φ, hmemTop]
    have hausS : IsHausdorff J S := by
      refine ⟨fun x hx => ?_⟩
      have hx' : φ.symm x = 0 := by
        apply hcomplete.toIsHausdorff.haus
        intro n
        have := (hSMod n (φ.symm x) 0).mpr ?_
        · simpa using this
        · simpa using hx n
      simpa using congrArg φ hx'
    have precS : IsPrecomplete J S := by
      refine ⟨fun f hf => ?_⟩
      have hf' : ∀ {m n : ℕ}, m ≤ n →
          φ.symm (f m) ≡ φ.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R R)] := by
        intro m n hmn
        exact (hSMod m _ _).mpr (by simpa using hf hmn)
      obtain ⟨L, hL⟩ := hcomplete.toIsPrecomplete.prec' (fun n => φ.symm (f n)) hf'
      refine ⟨φ L, fun n => ?_⟩
      have := (hSMod n (φ.symm (f n)) L).mp (by simpa using hL n)
      simpa using this
    exact { toIsHausdorff := hausS, toIsPrecomplete := precS })

section

universe v w

/-- Heterogeneous transfer of `P143`'s predicate (complete local ring) along a ring isomorphism
of commutative rings (same argument as `P143.well_defined`, without pinning `R` and `S` to a
shared universe). -/
theorem P143.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ hloc : IsLocalRing R, letI := hloc; IsAdicComplete (IsLocalRing.maximalIdeal R) R) :
    ∃ hloc : IsLocalRing S, letI := hloc; IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  obtain ⟨hloc, hcomplete⟩ := h
  have hlocS : IsLocalRing S := RingEquiv.isLocalRing φ
  refine ⟨hlocS, ?_⟩
  set I := IsLocalRing.maximalIdeal R with hI
  set J := IsLocalRing.maximalIdeal S with hJ
  have hJeq : Ideal.map (φ : R →+* S) I = J :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv φ)
  have hmem : ∀ n (x : R), x ∈ I ^ n ↔ φ x ∈ J ^ n := by
    intro n x
    rw [← hJeq, ← Ideal.map_pow]
    refine ⟨fun hx => Ideal.mem_map_of_mem _ hx, fun hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hx
    rwa [← φ.injective hyx]
  have hmemTop : ∀ n (x : R), x ∈ (I ^ n • (⊤ : Submodule R R)) ↔
      φ x ∈ (J ^ n • (⊤ : Submodule S S)) := by
    intro n x
    simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    exact hmem n x
  have hSMod : ∀ n (x y : R), x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔
      φ x ≡ φ y [SMOD (J ^ n • ⊤ : Submodule S S)] := by
    intro n x y
    rw [SModEq.sub_mem, SModEq.sub_mem, ← map_sub φ, hmemTop]
  have hausS : IsHausdorff J S := by
    refine ⟨fun x hx => ?_⟩
    have hx' : φ.symm x = 0 := by
      apply hcomplete.toIsHausdorff.haus
      intro n
      have := (hSMod n (φ.symm x) 0).mpr ?_
      · simpa using this
      · simpa using hx n
    simpa using congrArg φ hx'
  have precS : IsPrecomplete J S := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ {m n : ℕ}, m ≤ n →
        φ.symm (f m) ≡ φ.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      exact (hSMod m _ _).mpr (by simpa using hf hmn)
    obtain ⟨L, hL⟩ := hcomplete.toIsPrecomplete.prec' (fun n => φ.symm (f n)) hf'
    refine ⟨φ L, fun n => ?_⟩
    have := (hSMod n (φ.symm (f n)) L).mp (by simpa using hL n)
    simpa using this
  exact { toIsHausdorff := hausS, toIsPrecomplete := precS }

/-- `P143` is invariant under `ULift`. -/
theorem P143.ulift_iff : RingPropertyULifts.{v, w} P143 P143 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P143.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P143.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
