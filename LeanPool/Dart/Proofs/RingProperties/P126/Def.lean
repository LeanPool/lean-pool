/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P127.Def

/-! # Database of Ring Theory property 000126 -/

@[expose] public section

namespace DartLean

/-- `PROP_000126`, "Schreier domain": a normal domain (`P127`, i.e. an integrally closed
domain) in which every element is *primal*.

An element `a` is primal when, whenever `a ∣ b * c`, it factors as `a = b' * c'` with
`b' ∣ b` and `c' ∣ c`. The condition is spelled out directly. DART marks this property
    `commutative_only`, so commutativity is wrapped
existentially via `SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P126 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ P127 R ∧
    ∀ a b c : R, a ∣ b * c → ∃ b' c' : R, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
  (fun φ ⟨hnd, hprimal⟩ ↦ by
    refine ⟨P127.well_defined φ hnd, ?_⟩
    intro a b c hdvd
    have hdvd' : φ.symm a ∣ φ.symm b * φ.symm c := by
      rw [← map_mul]
      exact (map_dvd_iff φ.symm).mpr hdvd
    obtain ⟨b', c', heq, hb, hc⟩ := hprimal _ _ _ hdvd'
    refine ⟨φ b', φ c', ?_, ?_, ?_⟩
    · rw [← map_mul, ← heq, φ.apply_symm_apply]
    · simpa using map_dvd φ hb
    · simpa using map_dvd φ hc)

section

universe v w

theorem P126_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : P127 R ∧ ∀ a b c : R, a ∣ b * c → ∃ b' c' : R, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c) :
    P127 S ∧ ∀ a b c : S, a ∣ b * c → ∃ b' c' : S, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c := by
  obtain ⟨hnd, hprimal⟩ := h
  refine ⟨P127_transfer φ hnd, ?_⟩
  intro a b c hdvd
  have hdvd' : φ.symm a ∣ φ.symm b * φ.symm c := by
    rw [← map_mul]
    exact (map_dvd_iff φ.symm).mpr hdvd
  obtain ⟨b', c', heq, hb, hc⟩ := hprimal _ _ _ hdvd'
  refine ⟨φ b', φ c', ?_, ?_, ?_⟩
  · rw [← map_mul, ← heq, φ.apply_symm_apply]
  · simpa using map_dvd φ hb
  · simpa using map_dvd φ hc

theorem P126.ulift_iff : RingPropertyULifts.{v, w} P126 P126 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P126_transfer ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P126_transfer ULift.ringEquiv.symm hpred⟩

end

end DartLean
