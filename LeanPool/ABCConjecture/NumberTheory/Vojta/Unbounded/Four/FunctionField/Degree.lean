/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Nonconstant
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Zeros

/-!
# Degree identities for curve function fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open IntermediateField Module

variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F} [IsCurve F]

theorem Nonconstant.fdeg_eq {x : F} (hx : Nonconstant x) :
    fdeg x = Module.finrank K⟮x⟯ F := DivisorTheory.fdeg_eq hx

theorem Place.separate (P Q : Place F) (hne : P ≠ Q)
    {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x :=
  DivisorTheory.separate P Q hne ht hp hq

theorem Nonconstant.fdeg_pos (hx : Nonconstant x) : 0 < fdeg x := by
  have := hx.finite
  rw [hx.fdeg_eq]
  exact finrank_pos

@[simp] theorem fdeg_algebraMap (a : K) : fdeg (algebraMap K F a) = 0 := by simp [fdeg]
@[simp] theorem fdeg_zero : fdeg (0 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_one : fdeg (1 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_neg (x : F) : fdeg (-x) = fdeg x := by simp [fdeg]

theorem fdeg_pos_iff : 0 < fdeg x ↔ Nonconstant x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp at h, Nonconstant.fdeg_pos⟩

@[simp] theorem fdeg_inv (x : F) : fdeg x⁻¹ = fdeg x := by
  by_cases hx : Nonconstant x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [hx.inv.fdeg_eq, hx.fdeg_eq, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap, fdeg_algebraMap]


/-- Product formula on the curve. -/
@[simp] theorem deg_divs (x : F) : deg (divs x) = 0 := by
  have h := deg_poles x⁻¹
  rw [poles_inv, map_add, deg_poles, fdeg_inv] at h
  exact add_eq_left.mp h

theorem Nonconstant.exists_pole (hx : Nonconstant x) : ∃ P : Place F, P.ord x < 0 := by
  have : 0 < deg (poles x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos
  simpa only [poles_apply_pos] using exists_coeff_pos this

theorem Nonconstant.exists_zero (hx : Nonconstant x) : ∃ P : Place F, 0 < P.ord x := by
  simpa using hx.inv.exists_pole

theorem constant_of_reg (h : ∀ P : Place F, P.Reg x) :
    ∃ a, algebraMap K F a = x := by
  by_contra hn
  obtain ⟨P, hp⟩ := Nonconstant.exists_pole hn
  exact hp.not_ge (h P)

theorem nonempty_place (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    Nonempty (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨P, -⟩ := hx.exists_pole
  exact ⟨P⟩

theorem fdeg_eq_one_iff (hx : Nonconstant x) :
    fdeg x = 1 ↔ K⟮x⟯ = ⊤ := by rw [hx.fdeg_eq, finrank_eq_one_iff_eq_top]


variable [IsCurve L]

theorem fdeg_algebraMap_curve [Algebra F L] [IsScalarTower K F L] (x : F) :
    fdeg (algebraMap F L x) = fdeg x * finrank F L := by
  let φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  change fdeg (φ x) = _
  by_cases hx : Nonconstant x
  · rw [(hx.map φ).fdeg_eq, hx.fdeg_eq, finrank_mul_finrank]
    have h : K⟮φ x⟯ = K⟮x⟯.map φ := by rw [adjoin_map, Set.image_singleton]
    rw [h]
    exact (Algebra.finrank_eq_of_equiv_equiv (K⟮x⟯.equivMap φ).toRingEquiv
      (RingEquiv.refl L) rfl).symm
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

theorem surjective_of_fdeg_le (φ : F →ₐ[K] L) (hx : Nonconstant x)
    (h : fdeg (φ x) ≤ fdeg x) : Function.Surjective φ := by
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ => (φ.commutes _).symm
  have hp := (hx.map φ).fdeg_pos
  have he : fdeg (φ x) = fdeg x * finrank F L := fdeg_algebraMap_curve x
  have hr : finrank F L = 1 := by
    rw [he] at h hp
    exact le_antisymm ((Nat.mul_le_mul_left_iff hx.fdeg_pos).mp (by simpa))
      (Nat.pos_of_mul_pos_left hp)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2

end OAI.NumberTheory.Vojta.Unbounded.Four
