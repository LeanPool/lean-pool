/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.RingProperties.P111.Def
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Database of Ring Theory logic entry 000267 -/

@[expose] public section

namespace DartLean

namespace T267Aux

open scoped nonZeroDivisors
open FractionalIdeal

/-- Over a Dedekind domain every ideal is projective: it is torsion-free (hence flat, as
`Module.Flat` of torsion-free modules holds over Dedekind domains) and finitely presented
(Dedekind domains are Noetherian), and flat + finitely presented ⇒ projective. -/
theorem projective_of_isDedekindDomain {A : Type*} [CommRing A] [IsDedekindDomain A]
    (I : Ideal A) : Module.Projective A I := by
  have h1 : Module.IsTorsionFree A I :=
    Subtype.val_injective.moduleIsTorsionFree _ (fun _ _ => rfl)
  have h2 : Module.Flat A I := inferInstance
  have h3 : Module.Finite A I := inferInstance
  have h4 : Module.FinitePresentation A I := Module.finitePresentation_of_finite A I
  exact Module.Flat.projective_of_finitePresentation

/-- **Dual basis argument.** In a domain, a nonzero projective ideal is invertible as a fractional
ideal.

If `s : I →ₗ[A] (I →₀ A)` splits `Finsupp.linearCombination A id` and `0 ≠ a ∈ I`, then for every
`x ∈ I` and every `i : I` we have `a * s x i = x * s a i` (both sides come from applying `s` to the
element `a * x = x * a` of `I`). Hence `s a i / a` maps `I` into `A`, i.e. lies in `I⁻¹`, and
`∑ i, i * (s a i / a) = a / a = 1` lies in `I * I⁻¹`. -/
theorem coe_ideal_mul_inv {A : Type*} [CommRing A] [IsDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (I : Ideal A) (hI : I ≠ ⊥) (hp : Module.Projective A I) :
    (I : FractionalIdeal A⁰ K) * (I : FractionalIdeal A⁰ K)⁻¹ = 1 := by
  classical
  obtain ⟨s, hs⟩ := hp.out
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  set A₀ : I := ⟨a, haI⟩ with hA₀
  have hI0 : (I : FractionalIdeal A⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI
  have hak : algebraMap A K a ≠ 0 := fun hz =>
    ha0 ((injective_iff_map_eq_zero (algebraMap A K)).mp (IsFractionRing.injective A K) a hz)
  -- the key identity `a * s x i = x * s A₀ i`
  have key : ∀ (x : I) (i : I), a * (s x i) = (x : A) * (s A₀ i) := by
    intro x i
    have h1 : s (a • x) = s ((x : A) • A₀) := by
      congr 1
      apply Subtype.ext
      simp [hA₀, mul_comm]
    rw [map_smul, map_smul] at h1
    have h2 := congrArg (fun f : I →₀ A => f i) h1
    simpa using h2
  -- the elements of `I⁻¹`
  have hymem : ∀ i : I, algebraMap A K (s A₀ i) * (algebraMap A K a)⁻¹
      ∈ (I : FractionalIdeal A⁰ K)⁻¹ := by
    intro i
    rw [mem_inv_iff hI0]
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_coeIdeal _).mp hz
    rw [mem_one_iff]
    refine ⟨s ⟨x, hx⟩ i, ?_⟩
    have hk := key ⟨x, hx⟩ i
    have h3 : algebraMap A K a * algebraMap A K (s ⟨x, hx⟩ i)
        = algebraMap A K x * algebraMap A K (s A₀ i) := by
      rw [← map_mul, ← map_mul, hk]
    field_simp
    linear_combination h3
  -- `1` is in the product
  refine le_antisymm (by simpa [inv_eq] using
      (mul_one_div_le_one (I := (I : FractionalIdeal A⁰ K)) (K := K))) ?_
  rw [FractionalIdeal.one_le]
  have hsum : (s A₀).sum (fun i c => c • i) = A₀ := by
    have h := hs A₀
    rwa [Finsupp.linearCombination_apply] at h
  have hsumA : ∑ i ∈ (s A₀).support, (s A₀ i) * (i : A) = a := by
    have h := congrArg (fun v : I => (v : A)) hsum
    simpa [Finsupp.sum, Submodule.coe_sum, hA₀] using h
  have hcast : ∑ i ∈ (s A₀).support, algebraMap A K (i : A) * algebraMap A K (s A₀ i)
      = algebraMap A K a := by
    rw [← hsumA, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_mul, mul_comm]
  have hmem : ∑ i ∈ (s A₀).support,
        algebraMap A K (i : A) * (algebraMap A K (s A₀ i) * (algebraMap A K a)⁻¹)
      ∈ (I : FractionalIdeal A⁰ K) * (I : FractionalIdeal A⁰ K)⁻¹ := by
    rw [← mem_coeToSubmodule, coeToSubmodule_mul]
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ ?_
    · rw [mem_coeToSubmodule]
      exact (mem_coeIdeal _).mpr ⟨(i : A), i.property, rfl⟩
    · rw [mem_coeToSubmodule]; exact hymem i
  have hval : ∑ i ∈ (s A₀).support,
      algebraMap A K (i : A) * (algebraMap A K (s A₀ i) * (algebraMap A K a)⁻¹) = 1 := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, hcast, mul_inv_cancel₀ hak]
  rwa [hval] at hmem

/-- The converse: a commutative domain in which every ideal is projective is Dedekind.
Reduce an arbitrary nonzero fractional ideal to an integral one and apply `coe_ideal_mul_inv`. -/
theorem isDedekindDomain_of_projective {A : Type*} [CommRing A] [IsDomain A]
    (h : ∀ I : Ideal A, Module.Projective A I) : IsDedekindDomain A := by
  refine (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)).mpr ?_
  intro I hI
  obtain ⟨a, J, ha, hJ⟩ := exists_eq_spanSingleton_mul (K := FractionRing A) I
  suffices h₂ : I * (spanSingleton A⁰ (algebraMap _ _ a) * (J : FractionalIdeal A⁰ _)⁻¹) = 1 by
    rw [mul_inv_cancel_iff]
    exact ⟨_, h₂⟩
  subst hJ
  have hJ0 : J ≠ ⊥ := coeIdeal_ne_zero.mp (right_ne_zero_of_mul hI)
  rw [mul_assoc, mul_left_comm (J : FractionalIdeal A⁰ _), coe_ideal_mul_inv J hJ0 (h J), mul_one,
    ← map_mul, inv_mul_cancel₀, map_one]
  exact mt ((injective_iff_map_eq_zero (algebraMap A _)).mp (IsFractionRing.injective A _) _) ha

end T267Aux

variable {R : Type*} [Ring R]

/-- `LOG_000267`: a ring is a Dedekind domain iff it is commutative, a domain, and hereditary
(on the left and on the right).

`P70` (hereditary) is a plain, non-symmetric `RingProperty` formalized left-handedly, and DART
records the hereditary conclusion with side code `1` ("left and right"), so the conclusion is
spelled `P70.left R ∧ P70.right R`. Under the commutativity that is also being concluded the two
coincide, so the backwards direction below only ever consumes `P70.left R`. -/
@[dart_ring_theorem]
theorem T267 : P111 R ↔ P1 R ∧ P8 R ∧ (P70.left R ∧ P70.right R) := by
  dsimp [P1, P8, P70, P111, RingProperty.left, RingProperty.right]
  constructor
  · rintro ⟨hc, hD⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hleft : ∀ I : Ideal R, Module.Projective R I :=
      fun I => T267Aux.projective_of_isDedekindDomain I
    refine ⟨hc, inferInstance, hleft, ?_⟩
    exact RingProperty.right_of_isMulCommutative (P := P70) hc hleft
  · rintro ⟨hc, hdom, hleft, -⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hc, T267Aux.isDedekindDomain_of_projective hleft⟩

end DartLean
