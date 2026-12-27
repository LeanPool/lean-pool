/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear groups along a surjective local homomorphism

Let `φ : R → S` be a surjective homomorphism of commutative rings that reflects units, with `R`
finite, and let `K` be its kernel. A square matrix over `R` is invertible exactly when its image
is, so `GL n R` is the full preimage of `GL n S` under entrywise reduction, and every fibre of
reduction is a coset of the matrices with entries in `K`. This gives

  `|GL n R| = |K| ^ (|n| * |n|) * |GL n S|`,   `|Rˣ| = |K| * |Sˣ|`,

and, since `|SL n R| * |Rˣ| = |GL n R|` when `n` is nonempty,

  `|SL n R| * |K| = |K| ^ (|n| * |n|) * |SL n S|`.

The typical instance is the reduction `ℤ/pᵉℤ → ℤ/pℤ`, where `|K| = pᵉ⁻¹`.

## Main results

* `card_preimage_of_surjective`: the preimage of a set under a surjective homomorphism of
  finite additive groups has `|T| * |ker|` elements.
* `card_eq_card_ker_mul`: `|R| = |ker φ| * |S|` for a surjective homomorphism of finite rings.
* `card_GL_of_isLocalHom`, `card_units_of_isLocalHom`, `card_SL_mul_of_isLocalHom`: the three
  counts above.
-/

@[expose] public section

namespace LeanPool.LinearGroupsZModN

open Matrix

section Fibre

variable {A B : Type*} [AddGroup A] [AddGroup B] [Finite A]

/-- The preimage of a set `T` under a surjective homomorphism of finite additive groups has
`|T| * |ker f|` elements: every fibre is a coset of the kernel. -/
theorem card_preimage_of_surjective (f : A →+ B) (hf : Function.Surjective f) (T : Set B) :
    Nat.card {a : A // f a ∈ T} = Nat.card T * Nat.card f.ker := by
  have : Finite B := Finite.of_surjective f hf
  have : Fintype T := Fintype.ofFinite T
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (q := (· ∈ T)) fun _ ↦ Iff.rfl),
    Nat.card_sigma]
  rw [Finset.sum_congr rfl fun (t : T) _ ↦
    (Nat.card_congr (f.fiberEquivKerOfSurjective hf (t : B)) :
      Nat.card {a // f a = t} = Nat.card f.ker)]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card (α := T)]

end Fibre

variable {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]

/-- The matrices whose entries lie in the kernel of `φ` are the functions to that kernel. -/
def kerMapMatrixEquiv (φ : R →+* S) :
    (φ.mapMatrix (m := n) : Matrix n n R →+ Matrix n n S).ker ≃ (n → n → RingHom.ker φ) where
  toFun M i j := ⟨M.val i j, congrFun (congrFun (AddMonoidHom.mem_ker.mp M.property) i) j⟩
  invFun X := ⟨Matrix.of fun i j ↦ (X i j : R), AddMonoidHom.mem_ker.mpr <| by
    ext i j
    exact RingHom.mem_ker.mp (X i j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The kernel of entrywise reduction has `|K| ^ (|n| * |n|)` elements. -/
theorem card_ker_mapMatrix (φ : R →+* S) :
    Nat.card (φ.mapMatrix (m := n) : Matrix n n R →+ Matrix n n S).ker =
      Nat.card (RingHom.ker φ) ^ (Fintype.card n * Fintype.card n) := by
  rw [Nat.card_congr (kerMapMatrixEquiv φ), Nat.card_pi]
  simp [Nat.card_pi, Finset.prod_const, ← pow_mul]

/-- The units of a monoid as its elements that are units. -/
noncomputable def unitsEquivIsUnit {M : Type*} [Monoid M] : Mˣ ≃ {x : M // IsUnit x} where
  toFun u := ⟨u, u.isUnit⟩
  invFun x := x.property.unit
  left_inv _ := Units.ext rfl
  right_inv _ := rfl

/-- The general linear group as the matrices with unit determinant. -/
noncomputable def gLEquivIsUnitDet : GL n R ≃ {M : Matrix n n R // IsUnit M.det} :=
  unitsEquivIsUnit.trans (Equiv.subtypeEquivRight fun M ↦ isUnit_iff_isUnit_det M)

/-- A surjective homomorphism of finite rings: `|R| = |ker φ| * |S|`. -/
theorem card_eq_card_ker_mul [Finite R] (φ : R →+* S) (hφ : Function.Surjective φ) :
    Nat.card R = Nat.card (RingHom.ker φ) * Nat.card S := by
  have key := card_preimage_of_surjective (φ : R →+ S) hφ Set.univ
  have hk : Nat.card (φ : R →+ S).ker = Nat.card (RingHom.ker φ) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [RingHom.mem_ker])
  rw [hk, Nat.card_univ] at key
  rw [mul_comm, ← key]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Set.mem_univ _)).symm

variable [Finite R] (φ : R →+* S) [IsLocalHom φ] (hφ : Function.Surjective φ)
include hφ

/-- **Counting `GL` along a surjective local homomorphism.** If `φ : R → S` is surjective and
reflects units, then `|GL n R| = |ker φ| ^ (|n| * |n|) * |GL n S|`. -/
theorem card_GL_of_isLocalHom :
    Nat.card (GL n R) =
      Nat.card (RingHom.ker φ) ^ (Fintype.card n * Fintype.card n) * Nat.card (GL n S) := by
  have hsurj : Function.Surjective (φ.mapMatrix (m := n) : Matrix n n R →+ Matrix n n S) :=
    fun M ↦ by
      choose m hm using fun i j ↦ hφ (M i j)
      exact ⟨Matrix.of m, by ext i j; simp [hm]⟩
  have key := card_preimage_of_surjective _ hsurj {M | IsUnit M.det}
  rw [card_ker_mapMatrix] at key
  simp only [Set.coe_ofPred, Set.mem_ofPred_eq] at key
  rw [Nat.card_congr gLEquivIsUnitDet, Nat.card_congr (gLEquivIsUnitDet (R := S)), mul_comm,
    ← key]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ ?_)
  change _ ↔ IsUnit (φ.mapMatrix M).det
  rw [← RingHom.map_det, isUnit_map_iff]

/-- **Counting units along a surjective local homomorphism:** `|Rˣ| = |ker φ| * |Sˣ|`. -/
theorem card_units_of_isLocalHom :
    Nat.card Rˣ = Nat.card (RingHom.ker φ) * Nat.card Sˣ := by
  have key := card_preimage_of_surjective (φ : R →+ S) hφ {s | IsUnit s}
  simp only [Set.coe_ofPred, Set.mem_ofPred_eq] at key
  have hk : Nat.card (φ : R →+ S).ker = Nat.card (RingHom.ker φ) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [RingHom.mem_ker])
  rw [hk] at key
  rw [Nat.card_congr (unitsEquivIsUnit (M := R)), Nat.card_congr (unitsEquivIsUnit (M := S)),
    mul_comm, ← key]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun r ↦ (isUnit_map_iff φ r).symm)

/-- **Counting `SL` along a surjective local homomorphism.** For a nonempty index type,
`|SL n R| * |ker φ| = |ker φ| ^ (|n| * |n|) * |SL n S|`. -/
theorem card_SL_mul_of_isLocalHom [Nonempty n] :
    Nat.card (SpecialLinearGroup n R) * Nat.card (RingHom.ker φ) =
      Nat.card (RingHom.ker φ) ^ (Fintype.card n * Fintype.card n) *
        Nat.card (SpecialLinearGroup n S) := by
  have : Finite S := Finite.of_surjective φ hφ
  have hS : 0 < Nat.card Sˣ := Nat.card_pos
  have h := card_GL_of_isLocalHom (n := n) φ hφ
  rw [← card_SL_mul_card_units, ← card_SL_mul_card_units (R := S),
    card_units_of_isLocalHom φ hφ] at h
  refine Nat.eq_of_mul_eq_mul_right hS ?_
  rw [mul_assoc, h]
  ring

end LeanPool.LinearGroupsZModN
