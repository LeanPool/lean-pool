/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.GCDMonoid.Basic
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000123 -/

@[expose] public section

namespace DartLean

/-- DART's "GCD domain": a domain in which every pair of elements has a gcd. -/
@[dart_property]
def P123 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ IsGCDMonoid R)
  (fun {R S} _ _ φ ⟨hdom, hgcd⟩ ↦ by
    have hdomS := φ.isDomain_iff.mp hdom
    refine ⟨hdomS, ?_⟩
    obtain ⟨inst⟩ := hgcd
    refine ⟨{
      toIsCancelMulZero := inferInstance
      gcd := fun x y => φ (inst.gcd (φ.symm x) (φ.symm y))
      lcm := fun x y => φ (inst.lcm (φ.symm x) (φ.symm y))
      gcd_dvd_left := ?_
      gcd_dvd_right := ?_
      dvd_gcd := ?_
      gcd_mul_lcm := ?_
      lcm_zero_left := ?_
      lcm_zero_right := ?_ }⟩
    · exact fun x y => by
        have h := (map_dvd_iff φ).mpr (inst.gcd_dvd_left (φ.symm x) (φ.symm y))
        rwa [φ.apply_symm_apply] at h
    · exact fun x y => by
        have h := (map_dvd_iff φ).mpr (inst.gcd_dvd_right (φ.symm x) (φ.symm y))
        rwa [φ.apply_symm_apply] at h
    · intro a b c hac hab
      have hac' : φ.symm a ∣ φ.symm c := (map_dvd_iff φ.symm).mpr hac
      have hab' : φ.symm a ∣ φ.symm b := (map_dvd_iff φ.symm).mpr hab
      have h2 := (map_dvd_iff φ).mpr (inst.dvd_gcd hac' hab')
      rwa [φ.apply_symm_apply] at h2
    · intro x y
      have := (inst.gcd_mul_lcm (φ.symm x) (φ.symm y)).map (φ : R →* S)
      simpa using this
    · intro a
      simp [inst.lcm_zero_left]
    · intro a
      simp [inst.lcm_zero_right])

section

universe v w


theorem P123_transfer {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R ≃+* S) (hgcd : IsGCDMonoid R) : IsGCDMonoid S := by
  obtain ⟨inst⟩ := hgcd
  refine ⟨{
    toIsCancelMulZero := inferInstance
    gcd := fun x y => φ (inst.gcd (φ.symm x) (φ.symm y))
    lcm := fun x y => φ (inst.lcm (φ.symm x) (φ.symm y))
    gcd_dvd_left := ?_
    gcd_dvd_right := ?_
    dvd_gcd := ?_
    gcd_mul_lcm := ?_
    lcm_zero_left := ?_
    lcm_zero_right := ?_ }⟩
  · exact fun x y => by
      have h := (map_dvd_iff φ).mpr (inst.gcd_dvd_left (φ.symm x) (φ.symm y))
      rwa [φ.apply_symm_apply] at h
  · exact fun x y => by
      have h := (map_dvd_iff φ).mpr (inst.gcd_dvd_right (φ.symm x) (φ.symm y))
      rwa [φ.apply_symm_apply] at h
  · intro a b c hac hab
    have hac' : φ.symm a ∣ φ.symm c := (map_dvd_iff φ.symm).mpr hac
    have hab' : φ.symm a ∣ φ.symm b := (map_dvd_iff φ.symm).mpr hab
    have h2 := (map_dvd_iff φ).mpr (inst.dvd_gcd hac' hab')
    rwa [φ.apply_symm_apply] at h2
  · intro x y
    have := (inst.gcd_mul_lcm (φ.symm x) (φ.symm y)).map (φ : R →* S)
    simpa using this
  · intro a
    simp [inst.lcm_zero_left]
  · intro a
    simp [inst.lcm_zero_right]

theorem P123.ulift_iff : RingPropertyULifts.{v, w} P123 P123 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hgcd⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hdomR := ULift.ringEquiv.isDomain_iff.mp hdom
    have := hdom; have := hdomR
    exact ⟨hcommR, hdomR, P123_transfer ULift.ringEquiv hgcd⟩
  · rintro ⟨hcomm, hdom, hgcd⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hdomU := ULift.ringEquiv.symm.isDomain_iff.mp hdom
    have := hdom; have := hdomU
    exact ⟨hcommU, hdomU, P123_transfer ULift.ringEquiv.symm hgcd⟩

end

end DartLean
