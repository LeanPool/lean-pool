/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeMotion
public import Mathlib.Data.Finset.Card

/-! A lattice box crossed with the full symmetric group. Vertex
translations cover its square, and inserting the identity gives a
cover satisfying the more restrictive local definition. -/

@[expose] public noncomputable section
namespace BGT.Lattice
open Equiv Finset
open scoped Pointwise

variable {n R : ℕ} {a : Motion n}

/-- The lattice motions with arbitrary coordinate permutation and translation in the integer box.
-/
def box (n R : ℕ) : Finset (Motion n) :=
  (univ ×ˢ Fintype.piFinset (fun _ : Fin n => Icc (-(R : ℤ)) R)).image
    (fun p => ⟨p.1, p.2⟩)

/-- The set of translations by the corners of the box. -/
def corners (n R : ℕ) : Finset (Motion n) :=
  (univ : Finset (Fin n → Bool)).image fun b => trans (fun i => if b i then R else - (R : ℤ))

theorem mem_box : a ∈ box n R ↔ ∀ i, -(R : ℤ) ≤ a.vec i ∧ a.vec i ≤ R := by
  constructor
  · intro h
    obtain ⟨⟨p, v⟩, hv, rfl⟩ := mem_image.mp h
    simp only [mem_product, Fintype.mem_piFinset, mem_Icc] at hv
    exact hv.2
  intro h
  exact mem_image.mpr ⟨(a.rot, a.vec), mem_product.mpr ⟨mem_univ _,
    Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (h i))⟩, rfl⟩

theorem unit (n R) : 1 ∈ box n R := mem_box.mpr (by simp)

theorem inverse (ha : a ∈ box n R) : a⁻¹ ∈ box n R := by
  apply mem_box.mpr
  intro i
  have b := mem_box.mp ha (a.rot i)
  rw [vec_inv]
  omega

theorem corners_sub (n R) : corners n R ⊆ box n R := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := mem_image.mp ha
  apply mem_box.mpr
  intro i
  rw [vec_trans]
  have e : -(R : ℤ) ≤ R := by omega
  split <;> simp [e]

theorem corners_inv (ha : a ∈ corners n R) : a⁻¹ ∈ corners n R := by
  obtain ⟨b, _, rfl⟩ := mem_image.mp ha
  rw [trans_inv]
  refine mem_image.mpr ⟨fun i => !b i, mem_univ _,?_⟩
  congr 1
  funext i
  cases h : b i <;> simp [h]

theorem corners_size (n R) : (corners n R).card ≤ 2 ^ n := by
  unfold corners
  exact card_image_le.trans (by simp)

theorem cover (n R) : (box n R) ^ 2 ⊆ corners n R * box n R := by
  rw [sq]
  intro a ha
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp ha
  let b := fun i => decide (0 ≤ (x * y).vec i)
  let c := trans (fun i => if b i then (R : ℤ) else - (R : ℤ))
  refine mem_mul.mpr ⟨c, mem_image.mpr ⟨b, mem_univ _, rfl⟩, c⁻¹ * (x * y),?_, mul_inv_cancel_left
      _ _⟩
  apply mem_box.mpr
  intro i
  have f := mem_box.mp hx i
  have g := mem_box.mp hy (x.rot.symm i)
  simp only [c, vec_mul, vec_inv, rot_trans, rot_inv, inv_one, Perm.one_apply, vec_trans, b,
    decide_eq_true_eq]
  rw [show (1 : Perm (Fin n)).symm i = i by rfl]
  split <;> omega

end BGT.Lattice
