/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Henselian

/-! # Database of Ring Theory property 000150 -/

@[expose] public section

namespace DartLean

/-- `HenselianLocalRing` transferred along a ring equivalence: conjugate the Hensel-lifted
polynomial, evaluation point, and its root by `φ`/`φ.symm`, using that `Polynomial.map` commutes
with `eval`/`derivative`/`Monic` along ring homs, and that `φ` carries `maximalIdeal R` to
`maximalIdeal S` (`IsLocalRing.map_ringEquiv_maximalIdeal`). -/
theorem HenselianLocalRing.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    [HenselianLocalRing R] (φ : R ≃+* S) : HenselianLocalRing S where
  __ := (inferInstance : IsLocalRing S)
  is_henselian g hg b₀ hmem hunit := by
    set a₀ := φ.symm b₀ with ha₀
    set f := Polynomial.map φ.symm.toRingHom g with hf
    have hfmonic : f.Monic := hg.map φ.symm.toRingHom
    have heval : f.eval a₀ = φ.symm (g.eval b₀) := Polynomial.eval_map_apply φ.symm.toRingHom b₀
    have hmapSymm : (IsLocalRing.maximalIdeal S).map φ.symm = IsLocalRing.maximalIdeal R :=
      IsLocalRing.map_ringEquiv_maximalIdeal φ.symm
    have hmemR : f.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
      have hmemR' := Ideal.mem_map_of_mem (φ.symm : S →+* R) hmem
      rw [hmapSymm] at hmemR'
      rw [heval]
      change φ.symm (g.eval b₀) ∈ IsLocalRing.maximalIdeal R at hmemR'
      exact hmemR'
    have hderiv : f.derivative.eval a₀ = φ.symm (g.derivative.eval b₀) := by
      rw [hf, Polynomial.derivative_map, ha₀]
      exact Polynomial.eval_map_apply φ.symm.toRingHom b₀
    have hunitR : IsUnit (f.derivative.eval a₀) := by
      rw [hderiv]; exact (MulEquiv.isUnit_map φ.symm.toMulEquiv).mpr hunit
    obtain ⟨a, hroot, hclose⟩ :=
      HenselianLocalRing.is_henselian (R := R) f hfmonic a₀ hmemR hunitR
    have hgf : Polynomial.map φ.toRingHom f = g := by
      rw [hf, Polynomial.map_map]
      simp
    refine ⟨φ a, ?_, ?_⟩
    · have : g.eval (φ a) = φ (f.eval a) := by
        conv_lhs => rw [← hgf]
        exact Polynomial.eval_map_apply φ.toRingHom a
      rw [Polynomial.IsRoot, this, hroot.eq_zero, map_zero]
    · have hmap : (IsLocalRing.maximalIdeal R).map φ = IsLocalRing.maximalIdeal S :=
        IsLocalRing.map_ringEquiv_maximalIdeal φ
      have : φ a - b₀ = φ (a - a₀) := by
        rw [map_sub, ha₀]
        simp
      rw [this, ← hmap]
      exact Ideal.mem_map_of_mem (φ : R →+* S) hclose

/-- DART `PROP_000150` ("Henselian local"): *a commutative local ring in which every factorization
of a monic polynomial over `R/𝔪` into coprime monic factors lifts to `R[x]`*.

Formalized as Mathlib's `HenselianLocalRing` (simple roots modulo `𝔪` lift to roots). The two
agree: a `HenselianLocalRing` is a `HenselianRing R 𝔪`, and
`TauCeti.henselianRing_iff_forall_exists_monic_mul_eq` (Stacks 09XE) identifies `HenselianRing`
with coprime monic factorization lifting. `commutative_only`/`symmetric` are both `true` in DART,
so this is a `SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P150 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ HenselianLocalRing R)
  (fun {R S} _ _ φ h ↦ by
    have hloc : IsLocalRing S := φ.isLocalRing
    exact HenselianLocalRing.of_ringEquiv φ)

section

universe v w

/-- Heterogeneous transfer of `P150`'s predicate (Henselian local ring) along a ring
isomorphism of commutative rings. `HenselianLocalRing.of_ringEquiv` (defined alongside `P150`)
is already stated for independent universes, so no restatement is needed. -/
theorem P150.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : HenselianLocalRing R) : HenselianLocalRing S := by
  have hloc : IsLocalRing S := φ.isLocalRing
  exact HenselianLocalRing.of_ringEquiv φ

/-- `P150` is invariant under `ULift`. -/
theorem P150.ulift_iff : RingPropertyULifts.{v, w} P150 P150 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P150.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P150.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
