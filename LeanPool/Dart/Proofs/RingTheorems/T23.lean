/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P13.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Database of Ring Theory logic entry 000023 -/

@[expose] public section

namespace DartLean

open Module (End finrank)

/-- Every endomorphism of a finite-dimensional vector space over a division ring is
*unit regular*: `f = f * u * f` for some unit (i.e. automorphism) `u`.

Proof: pick a complement `K` of `ker f` and a complement `E` of `range f`. Then `f` restricts
to an isomorphism `g : K ≃ₗ range f`, and a dimension count gives `ker f ≃ₗ E`. Gluing
`g.symm : range f ≃ₗ K` and `E ≃ₗ ker f` across the two decompositions
`V = range f ⊕ E = K ⊕ ker f` produces an automorphism `w` of `V` which is a section of `f`
on `range f`, i.e. `f (w (f x)) = f x`. -/
theorem End_unit_regular {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]
    [FiniteDimensional D V] (f : End D V) : ∃ u : (End D V)ˣ, f = f * u * f := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl (LinearMap.range f)
  -- `g : K ≃ₗ range f`, the restriction of `f` to the complement `K` of its kernel.
  let g : K ≃ₗ[D] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl _ _ hK).symm.trans f.quotKerEquivRange
  have hg : ∀ k : K, ((g k : LinearMap.range f) : V) = f (k : V) := by
    intro k
    have hy : (Submodule.quotientEquivOfIsCompl _ _ hK).symm k
        = Submodule.Quotient.mk (k : V) :=
      (Submodule.quotientEquivOfIsCompl _ _ hK).symm_apply_eq.2
        (Submodule.quotientEquivOfIsCompl_apply_mk_right hK k).symm
    simp [g, hy]
  -- Dimension count: `ker f` and `E` have the same dimension, hence are isomorphic.
  have hfin : finrank D (LinearMap.ker f) = finrank D E := by
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) E
    rw [hE.sup_eq_top, hE.inf_eq_bot, finrank_top, finrank_bot] at h2
    omega
  let e₂ : (LinearMap.ker f) ≃ₗ[D] E := LinearEquiv.ofFinrankEq _ _ hfin
  let w : V ≃ₗ[D] V :=
    (Submodule.prodEquivOfIsCompl _ _ hE).symm.trans
      ((g.symm.prodCongr e₂.symm).trans (Submodule.prodEquivOfIsCompl K _ hK.symm))
  obtain ⟨u, hu⟩ : IsUnit (w : End D V) := (Module.End.isUnit_iff _).2 w.bijective
  refine ⟨u, ?_⟩
  rw [hu]
  ext x
  have hmem : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  change f x = f (w (f x))
  have hsymm : (Submodule.prodEquivOfIsCompl (LinearMap.range f) E hE).symm (f x)
      = ((⟨f x, hmem⟩ : ↥(LinearMap.range f)), (0 : ↥E)) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hE ⟨f x, hmem⟩
  have h1 : w (f x) = ((g.symm ⟨f x, hmem⟩ : ↥K) : V) := by
    simp only [w, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply,
      Submodule.coe_prodEquivOfIsCompl', map_zero, Submodule.coe_zero, add_zero]
  rw [h1, ← hg, g.apply_symm_apply]

universe u

/-- Unit regularity transfers along a ring isomorphism (this is `P13.well_defined`). -/
private theorem unit_regular_congr {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ u : Rˣ, x = x * u * x) : ∀ y : S, ∃ u : Sˣ, y = y * u * y :=
  P13.well_defined φ h

/-- A matrix ring over a division ring is unit regular. -/
theorem Matrix_unit_regular {ι D : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing D]
    (A : Matrix ι ι D) : ∃ u : (Matrix ι ι D)ˣ, A = A * u * A :=
  unit_regular_congr (matrixRingEquivEndVecMulOpposite (ι := ι) (A := D)).symm
    (P13.symmetric (R := End D (ι → D)) (fun f ↦ End_unit_regular f)) A

/-- A (dependent) product of unit regular rings is unit regular. -/
theorem Pi_unit_regular {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)]
    (h : ∀ i, ∀ x : R i, ∃ u : (R i)ˣ, x = x * u * x) :
    ∀ x : (∀ i, R i), ∃ u : (∀ i, R i)ˣ, x = x * u * x := by
  intro x
  choose u hu using fun i ↦ h i (x i)
  refine ⟨⟨fun i ↦ (u i : R i), fun i ↦ ((u i)⁻¹ : (R i)ˣ), ?_, ?_⟩, ?_⟩
  · funext i; simp
  · funext i; simp
  · funext i; exact hu i

variable {R : Type*} [Ring R]

/-- DART's `LOG_000023`: a semisimple ring is unit regular. -/
@[dart_ring_theorem]
theorem T23 : P5 R → P13 R := by
  dsimp [P5, P13]
  intro _
  obtain ⟨n, D, d, _, _, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  classical
  exact unit_regular_congr e.symm
    (Pi_unit_regular _ fun i A ↦ Matrix_unit_regular A)

end DartLean
