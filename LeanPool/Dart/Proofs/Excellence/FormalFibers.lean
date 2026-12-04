/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P133.Def
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.RingTheory.RegularLocalRing.Basic

/-! # Formal fibres of G-rings

Formal-fibre machinery for G-rings: regular ⟹ reduced, fiber regularity, geometrically regular
fibers, reduced completion.
-/

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct

/-- Specializing `HasGeometricallyRegularFormalFibers` to the trivial finite extension
`L = κ(q)` says that the formal fibre of `A` over `q` is itself a regular ring. -/
theorem HasGeometricallyRegularFormalFibers.isRegularRing_fiber {A : Type u} [CommRing A]
    [IsLocalRing A] (h : HasGeometricallyRegularFormalFibers A) (q : Ideal A) [q.IsPrime] :
    IsRegularRing (q.ResidueField ⊗[A] localCompletion A) := by
  have h2 := h q q.ResidueField (inferInstance : Module.Finite q.ResidueField q.ResidueField)
  have key : ((algebraMap q.ResidueField q.ResidueField).comp
      (algebraMap A q.ResidueField)).toAlgebra = (inferInstance : Algebra A q.ResidueField) :=
    Algebra.algebra_ext _ _ fun r ↦ rfl
  rw [key] at h2
  exact h2

open IsLocalRing in
/-- For a *local* Noetherian ring the Grothendieck (G-ring) condition specializes to geometric
regularity of the formal fibres of `R` itself: `R` is its own localization at its maximal ideal. -/
theorem IsGrothendieckRing.hasGeometricallyRegularFormalFibers {R : Type u} [CommRing R]
    [IsLocalRing R] (h : IsGrothendieckRing R) : HasGeometricallyRegularFormalFibers R := by
  have hu : (maximalIdeal R).primeCompl ≤ IsUnit.submonoid R := fun x hx ↦
    IsLocalRing.notMem_maximalIdeal.mp hx
  let e : R ≃ₐ[R] Localization.AtPrime (maximalIdeal R) :=
    IsLocalization.atUnits R (maximalIdeal R).primeCompl hu
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e.toRingEquiv.symm (h.2 _)

/-- **A flat algebra with reduced fibres over the minimal primes of a reduced Noetherian base is
reduced.**

`R` reduced Noetherian embeds into the finite product `∏ κ(p)` over its minimal primes, and `S` is
`R`-flat, so `S ↪ S ⊗_R ∏ κ(p) ≅ ∏ (S ⊗_R κ(p))`; each factor is reduced by hypothesis.

Note how little is assumed: only the fibres over the *minimal* primes are constrained, no
Noetherian hypothesis is placed on `S` (which matters for `S = R^∧`), and reducedness — not
    regularity — of
those fibres is all that is used.  This is the "reduced" analogue of the composition law for
regular ring maps (Stacks [07QI](https://stacks.math.columbia.edu/tag/07QI)), and unlike that law
it is elementary: it needs nothing like Algebra 10.112.8. -/
theorem isReduced_of_flat_of_isReduced_minimalPrimes_fibre {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
    (h : ∀ (p : Ideal R) [p.IsPrime], p ∈ minimalPrimes R → IsReduced (S ⊗[R] p.ResidueField)) :
    IsReduced S := by
  classical
  have : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have hp : ∀ p : minimalPrimes R, (p : Ideal R).IsPrime := fun p ↦
    Ideal.IsMinimalPrime.isPrime p.property
  let K : minimalPrimes R → Type u := fun p ↦ (p : Ideal R).ResidueField
  let f : R →ₐ[R] ∀ p, K p := AlgHom.pi fun p ↦ Algebra.ofId R (K p)
  -- `R ↪ ∏_{p minimal} κ(p)`, because `R` is reduced.
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ p : minimalPrimes R, x ∈ (p : Ideal R) := by
      intro p
      have h1 : algebraMap R (K p) x = 0 := by simpa [f, Algebra.ofId] using congrFun hx p
      exact Ideal.algebraMap_residueField_eq_zero.mp h1
    have : x ∈ nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr fun p hp ↦ hx' ⟨p, hp⟩
    simpa [nilradical_eq_zero R] using this
  -- Hence `S ⊗_R ∏ κ(p) ≅ ∏ (S ⊗_R κ(p))` is reduced.
  have : ∀ p : minimalPrimes R, IsReduced (S ⊗[R] K p) := fun p ↦ h (p : Ideal R) p.property
  have : IsReduced (S ⊗[R] ∀ p, K p) :=
    isReduced_of_injective
      (Algebra.TensorProduct.piRight R R S K).toRingEquiv.toRingHom
      (Algebra.TensorProduct.piRight R R S K).injective
  -- Flatness of `S` turns the embedding above into `S ↪ S ⊗_R ∏ κ(p)`.
  have hcomp : ∀ x : S,
      (Algebra.TensorProduct.includeLeftRingHom x : S ⊗[R] ∀ p, K p) =
        LinearMap.lTensor S f.toLinearMap ((TensorProduct.rid R S).symm x) := by
    intro x
    simp [Algebra.TensorProduct.includeLeftRingHom]
  have hlt : Function.Injective (LinearMap.lTensor S f.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  refine isReduced_of_injective
    (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] ∀ p, K p) ?_
  intro a b hab
  rw [hcomp, hcomp] at hab
  exact (TensorProduct.rid R S).symm.injective (hlt hab)

/-- **Ascent of reducedness to the completion.**  If `R` is a reduced Noetherian local ring whose
formal fibres are geometrically regular, then its `m`-adic completion is reduced.

Only the fibres over the *minimal* primes of `R` are used, and only their reducedness — not their
regularity, and not their *geometric* regularity.  See
`isReduced_of_flat_of_isReduced_minimalPrimes_fibre`, of which this is the special case
`S = R^∧`. -/
theorem isReduced_localCompletion {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsReduced R] (h : HasGeometricallyRegularFormalFibers R) : IsReduced (localCompletion R) := by
  refine isReduced_of_flat_of_isReduced_minimalPrimes_fibre (R := R) (localCompletion R)
    fun p _ _ ↦ ?_
  have : IsRegularRing (p.ResidueField ⊗[R] localCompletion R) := h.isRegularRing_fiber p
  have : IsReduced (p.ResidueField ⊗[R] localCompletion R) := TauCeti.IsRegularRing.isReduced
  exact isReduced_of_injective
    (Algebra.TensorProduct.comm R (localCompletion R) p.ResidueField).toRingEquiv.toRingHom
    (Algebra.TensorProduct.comm R (localCompletion R) p.ResidueField).injective

/-- **For a domain only the generic fibre matters.**  A flat algebra `S` over a domain `R` is
reduced as soon as `S ⊗_R K` is reduced, `K` a fraction field of `R`.

This is `isReduced_of_flat_of_isReduced_minimalPrimes_fibre` in the case where `(0)` is the only
minimal prime, but the proof is shorter: `R ↪ K` and `S` is flat, so `S = S ⊗_R R ↪ S ⊗_R K`. -/
theorem isReduced_of_flat_of_isReduced_tensor_fractionRing {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S] {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] (h : IsReduced (S ⊗[R] K)) : IsReduced S := by
  have hf : Function.Injective (Algebra.ofId R K).toLinearMap :=
    IsFractionRing.injective R K
  have hlt : Function.Injective (LinearMap.lTensor S (Algebra.ofId R K).toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have hcomp : ∀ x : S, (Algebra.TensorProduct.includeLeftRingHom x : S ⊗[R] K) =
      LinearMap.lTensor S (Algebra.ofId R K).toLinearMap ((TensorProduct.rid R S).symm x) := by
    intro x
    simp [Algebra.TensorProduct.includeLeftRingHom, Algebra.ofId]
  refine isReduced_of_injective (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] K) ?_
  intro a b hab
  rw [hcomp, hcomp] at hab
  exact (TensorProduct.rid R S).symm.injective (hlt hab)

/-- **A Noetherian local domain with reduced generic formal fibre is analytically unramified.**

This is exactly the hypothesis that `DartLean.isN1_of_isGrothendieckRing_of_finiteType` — and
hence `T358` — consumes about the local rings of the finite-type algebra: not the full G-ring
condition, but reducedness of the *single* formal fibre over `(0)`. -/
theorem isReduced_localCompletion_of_isDomain {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (h : IsReduced (localCompletion R ⊗[R] K)) : IsReduced (localCompletion R) :=
  isReduced_of_flat_of_isReduced_tensor_fractionRing (R := R) (K := K) (localCompletion R) h

end DartLean
