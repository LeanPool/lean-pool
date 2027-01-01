/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.RibbonGenus
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Quotient
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Faces of a graph rotation and Euler’s formula
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

section Faces

variable {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)

/-- The **facial walk permutation** `ρ⁻¹ * dartSymmPerm G` on `G.Dart`, sending `d ↦ ρ⁻¹ d.symm`
so successive darts traverse an oriented face boundary head-to-tail. -/
def rotationFacePerm : Perm G.Dart := ρ⁻¹ * dartSymmPerm G

lemma rotationFacePerm_def : rotationFacePerm G ρ = ρ⁻¹ * dartSymmPerm G := rfl

@[simp, grind =] lemma rotationFacePerm_apply (d : G.Dart) :
    rotationFacePerm G ρ d = ρ⁻¹ d.symm := rfl

/-- `rotationFacePerm G ρ` and `dartSymmPerm G * ρ` are inverses, hence share the same cycle
count. -/
theorem orbitCount_rotationFacePerm [Finite V] :
    orbitCount (rotationFacePerm G ρ) = orbitCount (dartSymmPerm G * ρ) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hinv : (rotationFacePerm G ρ)⁻¹ = dartSymmPerm G * ρ := by
    rw [rotationFacePerm_def, mul_inv_rev, inv_inv,
      show (dartSymmPerm G)⁻¹ = dartSymmPerm G from
        inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d ↦ by simp)]
  rw [← orbitCount_inv, hinv]

/-- The **faces** of a rotation system `ρ` on `G`: cycles of `rotationFacePerm G ρ`. -/
def RotationFace : Type _ := Quotient (SameCycle.setoid (rotationFacePerm G ρ))

/-- Computable `Fintype` on `SimpleGraph.RotationFace`. -/
instance instFintypeRotationFace [Fintype G.Dart] [DecidableEq G.Dart] :
    Fintype (RotationFace G ρ) :=
  @Quotient.fintype _ _ (SameCycle.setoid (rotationFacePerm G ρ))
    (inferInstanceAs (DecidableRel (SameCycle (rotationFacePerm G ρ))))

/-- The face incident to a dart `d` under `ρ`. -/
def rotationFaceOf (d : G.Dart) : RotationFace G ρ :=
  Quotient.mk (SameCycle.setoid (rotationFacePerm G ρ)) d

/-- Two darts bound the same face if and only if they lie in the same cycle of
`rotationFacePerm G ρ`. -/
theorem rotationFaceOf_eq_iff {d₁ d₂ : G.Dart} :
    rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂ ↔ (rotationFacePerm G ρ).SameCycle d₁ d₂ :=
  ⟨Quotient.exact, @Quotient.sound _ (SameCycle.setoid (rotationFacePerm G ρ)) d₁ d₂⟩

end Faces

private lemma dartFst_surjective_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hd : Nonempty G.Dart) :
    Function.Surjective (fun d : G.Dart ↦ d.fst) := fun v ↦ by
  obtain ⟨d₀⟩ := hd
  by_cases hv : v = d₀.fst
  · exact ⟨d₀, hv.symm⟩
  · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨⟨(v, w), hvw⟩, rfl⟩

/-- **Connected Euler Formula** for a graph rotation system: if `G` is finite, connected, and has
at least one dart, then `|V| - |E| + |F| = 2 - 2 * rotationGenus G ρ`. -/
theorem euler_formula_of_isGraphRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ) :
    (Fintype.card V : ℤ) - G.edgeFinset.card + Fintype.card (RotationFace G ρ) =
      2 - 2 * (rotationGenus G ρ : ℤ) := by
  have horb_comp :
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one
      (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn hρ)
  have htwo := two_mul_rotationGenus G ρ
  rw [horb_comp, dartEulerChar_def] at htwo
  have hV : orbitCount ρ = Fintype.card V := by
    let φ : Quotient (SameCycle.setoid ρ) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ h ↦ (hρ d₁ d₂).mp h
    have hbij : Function.Bijective φ :=
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
          Quotient.sound ((hρ d₁ d₂).mpr h)) h,
       fun v ↦ let ⟨d, hd⟩ := dartFst_surjective_of_connected hconn hd v; ⟨Quotient.mk _ d, hd⟩⟩
    rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]
  have hE : involutionEdgeCount (dartSymmPerm G) = G.edgeFinset.card := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
    rw [dart_card_eq_twice_card_edges] at h1; omega
  have hF : orbitCount (dartSymmPerm G * ρ) = Fintype.card (RotationFace G ρ) := by
    rw [← orbitCount_rotationFacePerm G ρ, orbitCount_def, ← Nat.card_eq_fintype_card]; rfl
  rw [hV, hE, hF] at htwo; omega

end SimpleGraph
