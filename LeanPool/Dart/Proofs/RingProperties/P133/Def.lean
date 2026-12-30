/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Completion.AdicCompletion
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import LeanPool.Dart.RingProperty
public import Mathlib.Data.Nat.Choose.Multinomial
public import LeanPool.Dart.Proofs.Framework.ULiftShrink
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000133 -/

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct

/-- The `m`-adic completion `Â` of a local ring `A`. -/
abbrev localCompletion (A : Type u) [CommRing A] [IsLocalRing A] : Type u :=
  AdicCompletion (IsLocalRing.maximalIdeal A) A

/-- The formal fibers of a local ring `A` are geometrically regular.

The *formal fibers* of `A` are the fibers of `Spec Â → Spec A`, where `Â` is the `m`-adic
completion of `A`; the fiber over a prime `q` is `Spec (Â ⊗_A κ(q))`.  Following
Stacks 0382, a `κ(q)`-algebra is *geometrically regular* when its base change to every finite
field extension `L / κ(q)` is a regular ring; here that base change is
`(Â ⊗_A κ(q)) ⊗_{κ(q)} L ≅ Â ⊗_A L`, which is the form used below (it avoids having to carry
the intermediate fiber ring and its `κ(q)`-algebra structure).

`L` is quantified over `Type u`, the universe of `A` itself.  This is no loss of generality:
every finite extension of `κ(q)` is `κ(q)`-isomorphic to one of the form
`κ(q)[X] ⧸ (f) : Type u`. -/
def HasGeometricallyRegularFormalFibers (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (q : Ideal A) [q.IsPrime] (L : Type u) [Field L] [Algebra q.ResidueField L],
    Module.Finite q.ResidueField L →
    letI : Algebra A L :=
      ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
    IsRegularRing (L ⊗[A] localCompletion A)

/-- A ring is *Grothendieck* (a *G-ring*) if it is Noetherian and, for every prime `p`, the
formal fibers of the local ring `R_p` are geometrically regular — i.e. `R_p → (R_p)^` is a
regular homomorphism.  (Flatness of `R_p → (R_p)^`, the other half of "regular homomorphism",
is automatic for a Noetherian local ring, so it is not part of the statement.) -/
def IsGrothendieckRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsPrime], HasGeometricallyRegularFormalFibers (Localization.AtPrime p)

section

universe a b c

open scoped TensorProduct

/-- Regularity of the formal fiber `L ⊗[A] Â` is invariant under replacing the finite residue-field
extension `L` by a `κ(q)`-algebra-isomorphic copy `L'`, with the base local ring `A` and prime `q`
held fixed. `η` need only be `κ(q)`-linear (not `A`-linear): since the `A`-algebra structure on `L`
and `L'` both factor through `κ(q)`, `η` automatically restricts to an `A`-algebra map
(`AlgEquiv.restrictScalars`), so `Algebra.TensorProduct.congr` transports the whole tensor
product. Used to move `L` across universes in
`HasGeometricallyRegularFormalFibers.any_universe`. -/
theorem isRegularRing_tensor_congr_of_algEquiv {A : Type*} [CommRing A] [IsLocalRing A]
    (q : Ideal A) [q.IsPrime] {L L' : Type*} [Field L] [Field L'] [Algebra q.ResidueField L]
    [Algebra q.ResidueField L'] (η : L ≃ₐ[q.ResidueField] L')
    (hA : letI : Algebra A L :=
        ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
      IsRegularRing (L ⊗[A] localCompletion A)) :
    letI : Algebra A L' :=
      ((algebraMap q.ResidueField L').comp (algebraMap A q.ResidueField)).toAlgebra
    IsRegularRing (L' ⊗[A] localCompletion A) := by
  let _ : Algebra A L :=
    ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
  let _ : Algebra A L' :=
    ((algebraMap q.ResidueField L').comp (algebraMap A q.ResidueField)).toAlgebra
  have htower : IsScalarTower A q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have htower' : IsScalarTower A q.ResidueField L' := IsScalarTower.of_algebraMap_eq' rfl
  let ηA : L ≃ₐ[A] L' := η.restrictScalars A
  let e : L ⊗[A] localCompletion A ≃ₐ[A] L' ⊗[A] localCompletion A :=
    Algebra.TensorProduct.congr ηA (AlgEquiv.refl (R := A) (A₁ := localCompletion A))
  exact IsRegularRing.of_ringEquiv e.toRingEquiv

/-- The geometric-regularity condition quantified over residue-field extensions in `A`'s own
universe implies it for extensions `L` in *any* universe: shrink `L` (`exists_field_shrink`) and
transport along `isRegularRing_tensor_congr_of_algEquiv`. -/
theorem HasGeometricallyRegularFormalFibers.any_universe {A : Type a} [CommRing A]
    [IsLocalRing A] (h : HasGeometricallyRegularFormalFibers A) (q : Ideal A) [q.IsPrime]
    (L : Type c) [Field L] [Algebra q.ResidueField L] (hfin : Module.Finite q.ResidueField L) :
    letI : Algebra A L :=
      ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
    IsRegularRing (L ⊗[A] localCompletion A) := by
  obtain ⟨L₀, _, _, hfin₀, ⟨e⟩⟩ := exists_field_shrink (K := q.ResidueField) hfin
  exact isRegularRing_tensor_congr_of_algEquiv q e (h q L₀ hfin₀)

/-- Having geometrically regular formal fibers is invariant under a ring isomorphism of local
rings (`A` and `B` need not share a universe; `HasGeometricallyRegularFormalFibers.any_universe`
moves the field extension `L` across universes). -/
theorem HasGeometricallyRegularFormalFibers.of_ringEquiv' {A : Type a} {B : Type b} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    (h : HasGeometricallyRegularFormalFibers A) : HasGeometricallyRegularFormalFibers B := by
  intro q hq L hL halg hfin
  let q' : Ideal A := q.comap (e : A →+* B)
  have hq' : q'.IsPrime := q.comap_isPrime (e : A →+* B)
  let ρ : q'.ResidueField →+* q.ResidueField := Ideal.ResidueField.map q' q (e : A →+* B) rfl
  have hρ : Function.Bijective ρ :=
    RingHom.SurjectiveOnStalks.residueFieldMap_bijective (RingEquiv.surjectiveOnStalks e) q' q rfl
  let _ : Algebra q'.ResidueField q.ResidueField := ρ.toAlgebra
  let _ : Algebra q'.ResidueField L := ((algebraMap q.ResidueField L).comp ρ).toAlgebra
  have : IsScalarTower q'.ResidueField q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite q'.ResidueField q.ResidueField :=
    Module.Finite.of_surjective (Algebra.linearMap q'.ResidueField q.ResidueField) hρ.surjective
  have hfin' : Module.Finite q'.ResidueField L := Module.Finite.trans q.ResidueField L
  let _ : Algebra A L :=
    ((algebraMap q'.ResidueField L).comp (algebraMap A q'.ResidueField)).toAlgebra
  let _ : Algebra B L :=
    ((algebraMap q.ResidueField L).comp (algebraMap B q.ResidueField)).toAlgebra
  have hreg : IsRegularRing (L ⊗[A] localCompletion A) := h.any_universe q' L hfin'
  have hsq : ∀ a : A, algebraMap A L a = algebraMap B L (e a) := fun a ↦
    congrArg (algebraMap q.ResidueField L)
      (Ideal.ResidueField.map_algebraMap q' q (e : A →+* B) rfl a)
  let _ : Algebra B (localCompletion A) :=
    ((algebraMap A (localCompletion A)).comp (e.symm : B →+* A)).toAlgebra
  have hsmulL : ∀ (a : A) (l : L), a • l = e a • l := fun a l ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, hsq a]
  have hsmulC : ∀ (a : A) (x : localCompletion A), a • x = e a • x := fun a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    change algebraMap A (localCompletion A) a = algebraMap A (localCompletion A) (e.symm (e a))
    rw [e.symm_apply_apply]
  have : SMulCommClass B A L := ⟨fun b a l ↦ by
    simp only [Algebra.smul_def]
    rw [mul_left_comm]⟩
  have : TensorProduct.CompatibleSMul B A L (localCompletion A) := ⟨fun a l x ↦ by
    rw [hsmulL a l, hsmulC a x, TensorProduct.smul_tmul]⟩
  have : TensorProduct.CompatibleSMul A B L (localCompletion A) := ⟨fun b l x ↦ by
    rw [← e.apply_symm_apply b, ← hsmulL (e.symm b) l, ← hsmulC (e.symm b) x,
      TensorProduct.smul_tmul]⟩
  let f : localCompletion A ≃+* localCompletion B := maximalAdicCompletionCongr e
  let fₐ : localCompletion A ≃ₐ[B] localCompletion B := AlgEquiv.ofCommutes f (fun b ↦
    (maximalAdicCompletionCongr_of e (e.symm b)).trans
      (congrArg (AdicCompletion.of (IsLocalRing.maximalIdeal B) B) (e.apply_symm_apply b)))
  let E1 := Algebra.TensorProduct.equivOfCompatibleSMul B A ℕ L (localCompletion A)
  let E2 := Algebra.TensorProduct.congr (R := B) (AlgEquiv.refl (R := B) (A₁ := L)) fₐ
  exact IsRegularRing.of_ringEquiv (E1.toRingEquiv.trans E2.toRingEquiv)

/-- Being a Grothendieck ring is invariant under a ring isomorphism (`R` and `S` need not share a
universe). -/
theorem IsGrothendieckRing.of_ringEquiv' {R : Type a} {S : Type b} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (h : IsGrothendieckRing R) : IsGrothendieckRing S := by
  obtain ⟨hnoeth, hff⟩ := h
  refine ⟨isNoetherianRing_of_ringEquiv R φ, fun P hP ↦ ?_⟩
  have hp : (Ideal.comap (φ : R →+* S) P).IsPrime := P.comap_isPrime (φ : R →+* S)
  have e : Localization.AtPrime (Ideal.comap (φ : R →+* S) P) ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv _ _ φ (φ.map_primeCompl_comap_eq P)
  exact HasGeometricallyRegularFormalFibers.of_ringEquiv' e (hff _)

end

/-- `PROP_000133` — **Grothendieck**: Noetherian, with geometrically regular formal fibers. -/
@[dart_property]
def P133 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ IsGrothendieckRing R)
  (fun {_ _} _ _ φ h ↦ h.of_ringEquiv' φ)

section

universe v w

/-- `P133` is invariant under `ULift`, via `IsGrothendieckRing.of_ringEquiv'`. -/
theorem P133.ulift_iff : RingPropertyULifts.{v, w} P133 P133 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hG⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, hG.of_ringEquiv' ULift.ringEquiv⟩
  · rintro ⟨hcomm, hG⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, hG.of_ringEquiv' ULift.ringEquiv.symm⟩

end

end DartLean
