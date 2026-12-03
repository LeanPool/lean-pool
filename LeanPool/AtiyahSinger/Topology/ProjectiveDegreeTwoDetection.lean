/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EvenCohomologyPolynomialEvaluation
public import LeanPool.AtiyahSinger.Topology.SingularCohomologyPowerCombination

/-!
# Degree-two detection by the two projective axes

Public module ID: M2011.

A two-term Leray--Hirsch decomposition on an iterated projective line bundle
makes restriction to its two axes jointly injective in degree two. The first
axis detects the base term. The second detects the degree-zero coefficient
of the tautological root; degree-zero pullback identifies that coefficient
with a class on the original base. There is no mixed term in degree two.

This formulation keeps the actual pullback maps and root restrictions as
explicit hypotheses, so it applies to the original projector model without
replacing its spaces or maps. It is the degree-two consequence of the ordinary
Leray--Hirsch theorem used in the line-bundle tensor formula.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open CategoryTheory Opposite

universe u

private def cohomologyPowerTerm
    (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2) (i : Fin 2)
    (w : singularCohomology R X (2 * (1 - i.val))) : singularCohomology R Y 2 :=
  (eqToIso (congrArg (fun k ↦ singularCohomology R Y (2 * k))
    (Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)))).hom
    (singularCohomologyEvenCup R Y (1 - i.val) i.val
      (singularCohomologyPullback R p (2 * (1 - i.val)) w)
      (singularCohomologyDegreeTwoPow R Y t i.val))

private theorem cohomologyPowerTerm_zero
    (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2) (w : singularCohomology R X 2) :
    cohomologyPowerTerm R p t 0 w = singularCohomologyPullback R p 2 w := by
  apply singularEvenCohomologyOf_injective R Y 1
  simp only [cohomologyPowerTerm, singularEvenCohomologyOf_eqToIso,
    singularEvenCohomologyOf_cup, singularEvenCohomologyOf_degreeTwoPow,
    Fin.val_zero, pow_zero, mul_one]

private theorem cohomologyDegreeTwoPow_atOne (R : Type) [CommRing R]
    {Y : Type u} [TopologicalSpace Y] (t : singularCohomology R Y 2) :
    singularCohomologyDegreeTwoPow R Y t 1 = t := by
  apply singularEvenCohomologyOf_injective R Y 1
  simp only [singularEvenCohomologyOf_degreeTwoPow, pow_one]

private theorem degreeCastCup (R : Type) [CommRing R]
    {Y : Type u} [TopologicalSpace Y] (a : singularCohomology R Y 0) (t : singularCohomology R Y 2)
    (k : ℕ) (hk : k = 2) :
    HEq (singularCohomologyCup R Y 0 k a
      ((eqToIso (congrArg (singularCohomology R Y) hk.symm)).hom t))
      (singularCohomologyCup R Y 0 2 a t) := by
  subst k
  simp only [eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]
  rfl
private theorem cohomologyEvenCup_zero_two (R : Type) [CommRing R]
    {Y : Type u} [TopologicalSpace Y]
    (a : singularCohomology R Y 0) (t : singularCohomology R Y 2) :
    singularCohomologyEvenCup R Y 0 1 a t = singularCohomologyCup R Y 0 2 a t := by
  have hs := singularCohomologyEvenCup_apply R Y 0 1 a t
  simp only [eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply, Nat.mul_zero] at hs
  have h : singularCohomologyCup R Y 0 (2 * 1) a t = singularCohomologyCup R Y 0 2 a t :=
    eq_of_heq (degreeCastCup R a t (2 * 1) (Nat.mul_one 2))
  exact hs.trans h

private theorem cohomologyEvenCup_pullbackTransport (R : Type) [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2)
    (w : singularCohomology R X 0) (k : ℕ) (hk : k = 0) :
    HEq (singularCohomologyEvenCup R Y k 1
      (singularCohomologyPullback R p (2 * k)
        ((eqToIso (congrArg (fun i ↦ singularCohomology R X (2 * i)) hk.symm)).hom w)) t)
      (singularCohomologyEvenCup R Y 0 1 (singularCohomologyPullback R p 0 w) t) := by
  subst k
  simp only [eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply, Nat.mul_zero]
  rfl

private theorem cohomologyPowerTerm_one
    (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2) (w : singularCohomology R X 0) :
    cohomologyPowerTerm R p t 1 w =
      singularCohomologyCup R Y 0 2 (singularCohomologyPullback R p 0 w) t := by
  simp only [cohomologyPowerTerm, Fin.val_one, eqToIso_refl,
    Iso.refl_hom, ModuleCat.id_apply, cohomologyDegreeTwoPow_atOne]
  exact (eq_of_heq (cohomologyEvenCup_pullbackTransport R p t w (1 - 1) (Nat.sub_self 1))).trans
    (cohomologyEvenCup_zero_two R (singularCohomologyPullback R p 0 w) t)

private theorem cohomologyPowerCombination_twoTerm
    (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2)
    (v : singularCohomology R X 2 × singularCohomology R X 0) :
    (singularCohomologyPowerCombination R p t 2 1 (fun i ↦ Nat.le_of_lt_succ i.isLt))
        ((LinearEquiv.piFinTwo R
          (fun i : Fin 2 ↦ (singularCohomology R X (2 * (1 - i.val)) : Type u))).symm v) =
      singularCohomologyPullback R p 2 v.1 +
        singularCohomologyCup R Y 0 2 (singularCohomologyPullback R p 0 v.2) t := by
  let e := LinearEquiv.piFinTwo R
    (fun i : Fin 2 ↦ (singularCohomology R X (2 * (1 - i.val)) : Type u))
  have he₀ : (e.symm v) 0 = v.1 := congrArg Prod.fst (e.apply_symm_apply v)
  have he₁ : (e.symm v) 1 = v.2 := congrArg Prod.snd (e.apply_symm_apply v)
  let Q (i : Fin 2) := cohomologyPowerTerm R p t i ((e.symm v) i)
  have hQ : singularCohomologyPowerCombination R p t 2 1
      (fun i ↦ Nat.le_of_lt_succ i.isLt) (e.symm v) = Q 0 + Q 1 :=
    (singularCohomologyPowerCombination_apply R p t 2 1
      (fun i ↦ Nat.le_of_lt_succ i.isLt) (e.symm v)).trans (Fin.sum_univ_two Q)
  have h₀ : Q 0 = cohomologyPowerTerm R p t 0 v.1 :=
    congrArg (cohomologyPowerTerm R p t 0) he₀
  have h₁ : Q 1 = cohomologyPowerTerm R p t 1 v.2 :=
    congrArg (cohomologyPowerTerm R p t 1) he₁
  exact hQ.trans (congrArg₂ (· + ·)
    (h₀.trans (cohomologyPowerTerm_zero R p t v.1))
    (h₁.trans (cohomologyPowerTerm_one R p t v.2)))

/-- With two powers, the degree-two comparison has exactly its base and root terms. -/
theorem singularCohomology_two_term_bijective_of_powerCombination
    (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y, X)) (t : singularCohomology R Y 2)
    (hb : Function.Bijective (singularCohomologyPowerCombination R p t 2 1
      (fun i ↦ Nat.le_of_lt_succ i.isLt))) :
    Function.Bijective (fun v : singularCohomology R X 2 × singularCohomology R X 0 ↦
      singularCohomologyPullback R p 2 v.1 +
        singularCohomologyCup R Y 0 2 (singularCohomologyPullback R p 0 v.2) t) := by
  let e := LinearEquiv.piFinTwo R
    (fun i : Fin 2 ↦ (singularCohomology R X (2 * (1 - i.val)) : Type u))
  let C := singularCohomologyPowerCombination R p t 2 1
    (fun i ↦ Nat.le_of_lt_succ i.isLt)
  have h := cohomologyPowerCombination_twoTerm R p t
  have he : Function.Bijective (fun v : singularCohomology R X 2 ×
      singularCohomology R X 0 ↦ C (e.symm v)) := hb.comp e.symm.bijective
  constructor
  · intro x y hxy
    exact he.injective ((h x).trans (hxy.trans (h y).symm))
  · intro y
    obtain ⟨x, hx⟩ := he.surjective y
    exact ⟨x, (h x).symm.trans hx⟩

/-- The two axes detect degree-two cohomology in successive projective-line decompositions. -/
theorem singularCohomology_eq_zero_of_projective_axes
    (R : Type) [CommRing R] {X Y Z W : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (p₁ : C(Y, X)) (p₂ : C(Z, X)) (q : C(W, Y))
    (a : C(Y, W)) (b : C(Z, W))
    (ha : q.comp a = ContinuousMap.id Y) (hb : p₁.comp (q.comp b) = p₂)
    (η : singularCohomology R W 2) (τ : singularCohomology R Z 2)
    (hηa : singularCohomologyPullback R a 2 η = 0)
    (hηb : singularCohomologyPullback R b 2 η = τ)
    (hzero : Function.Surjective (singularCohomologyPullback R p₁ 0))
    (hdecomp : ∀ c : singularCohomology R W 2,
      ∃ A : singularCohomology R Y 2, ∃ B : singularCohomology R Y 0,
        c = singularCohomologyPullback R q 2 A +
          singularCohomologyCup R W 0 2 (singularCohomologyPullback R q 0 B) η)
    (hinj : Function.Injective (fun v : singularCohomology R X 2 ×
        singularCohomology R X 0 ↦
      singularCohomologyPullback R p₂ 2 v.1 +
        singularCohomologyCup R Z 0 2 (singularCohomologyPullback R p₂ 0 v.2) τ))
    (c : singularCohomology R W 2)
    (hca : singularCohomologyPullback R a 2 c = 0)
    (hcb : singularCohomologyPullback R b 2 c = 0) : c = 0 := by
  -- Pullback composition is used only for these actual maps, with their original cochain functor.
  have hcomp {U V T : Type u} [TopologicalSpace U] [TopologicalSpace V]
      [TopologicalSpace T] (f : C(V, U)) (g : C(T, V)) (k : ℕ)
      (x : singularCohomology R U k) :
      singularCohomologyPullback R g k (singularCohomologyPullback R f k x) =
        singularCohomologyPullback R (f.comp g) k x := by
    exact (congrArg (fun m ↦ m x)
      ((singularCohomologyFunctor R k).map_comp
        (TopCat.ofHom f).op (TopCat.ofHom g).op)).symm
  obtain ⟨A, B, hc⟩ := hdecomp c
  obtain ⟨B₀, rfl⟩ := hzero B
  -- The root vanishes on the first axis, so the whole degree-two base coefficient vanishes.
  have hA : A = 0 := by
    have h := congrArg (singularCohomologyPullback R a 2) hc
    rw [hca, map_add, singularCohomologyPullback_cup R a 0 2, hηa, map_zero, add_zero,
      hcomp, ha] at h
    have hid : singularCohomologyPullback R (ContinuousMap.id Y) 2 = 𝟙 _ :=
      (singularCohomologyFunctor R 2).map_id _
    rw [hid] at h
    exact h.symm
  rw [hA, map_zero, zero_add] at hc
  -- On the second axis the remaining term is the pulled-back base coefficient times τ.
  have hB : singularCohomologyCup R Z 0 2
      (singularCohomologyPullback R p₂ 0 B₀) τ = 0 := by
    have h := congrArg (singularCohomologyPullback R b 2) hc
    rw [hcb, singularCohomologyPullback_cup R b 0 2, hηb, hcomp, hcomp, hb] at h
    exact h.symm
  have hB₀ : B₀ = 0 := by
    have hpair : ((0 : singularCohomology R X 2), B₀) = (0, (0 : singularCohomology R X 0)) := by
      apply hinj
      simpa only [map_zero, zero_add, LinearMap.zero_apply] using hB
    exact congrArg Prod.snd hpair
  -- Both original Leray--Hirsch coefficients are now zero.
  simpa only [hB₀, map_zero, LinearMap.zero_apply] using hc

end AtiyahSinger
