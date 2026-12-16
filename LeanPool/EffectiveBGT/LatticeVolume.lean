/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeCosets

/-! Counting finite-by-nilpotent pieces of the box. In a fibre of a
fixed permutation, any one moved coordinate can be recovered from
the other coordinates. We use its slot to record the permutation. -/

@[expose] public noncomputable section
namespace BGT.Lattice
open Equiv Finset
open scoped Pointwise

variable {n R S : ℕ} {a b : Motion n} {P : Finset (Motion n)}
  {H : Subgroup (Motion n)} {I : Subgroup H} {i : Fin n}

open Classical in
/-- The integer lattice points with all coordinates in the interval `[-R, R]`. -/
def cube (n R : ℕ) := Fintype.piFinset (fun _ : Fin n => Icc (-(R : ℤ)) R)

open Classical in
theorem mem_cube {v} : v ∈ cube n R ↔ ∀ i, -(R : ℤ) ≤ v i ∧ v i ≤ R := by
  simp [cube]

open Classical in
theorem cube_size (n R) : (cube n R).card = (2 * R + 1) ^ n := by
  have eq : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  simp [cube, Fintype.card_piFinset, Int.card_Icc, eq]

open Classical in
theorem box_size (n R) : (box n R).card = n.factorial * (2 * R + 1) ^ n := by
  let f := fun p : (Perm (Fin n)) × (Fin n → ℤ) => Motion.mk p.1 p.2
  have inj : Function.Injective f := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    simpa only [f, Motion.mk.injEq, Prod.mk.injEq] using h
  change ((univ ×ˢ cube n R).image f).card = _
  rw [card_image_of_injective _ inj, card_product, cube_size]
  simp [Fintype.card_perm]

open Classical in
theorem box_mul : box n R * box n S ⊆ box n (R + S) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
  apply mem_box.mpr
  intro i
  have v := mem_box.mp ha i
  have w := mem_box.mp hb (a.rot.symm i)
  rw [vec_mul]
  omega

open Classical in
theorem box_pow (n R d : ℕ) : (box n R) ^ d ⊆ box n (d * R) := by
  induction d with
  | zero =>
    rw [pow_zero]
    intro x hx
    rw [mem_one.mp hx]
    exact unit _ _
  | succ d ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_subset_mul ih (Subset.refl _)).trans box_mul

open Classical in
theorem in_fibre (I : Subgroup H) [I.Normal] [Finite I] [Group.IsNilpotent (H ⧸ I)]
    (ha : a ∈ H) (hb : b ∈ H) (eq : a.rot = b.rot) {s : Motion n} (hs : s ∈ H)
    (i : Fin n) : a.vec i - b.vec i = a.vec (s.rot i) - b.vec (s.rot i) := by
  have e : a * b⁻¹ = trans (a.vec - b.vec) := by
    ext <;> simp [eq, sub_eq_add_neg]
  have z := H.mul_mem ha (H.inv_mem hb)
  rw [e] at z
  have h := congrFun (fixed I hs z) (s.rot i)
  simpa only [diff, Equiv.symm_apply_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using h

open Classical in
theorem sharp (I : Subgroup H) [I.Normal] [Finite I] [Group.IsNilpotent (H ⧸ I)]
    (h : (P : Set (Motion n)) ⊆ H) (sub : P ⊆ box n R) (big : n.factorial ≤ 2 * R + 1) :
    P.card ≤ (2 * R + 1) ^ n := by
  rw [← cube_size]
  by_cases all : ∀ a ∈ H, a.rot = 1
  · let f : ↥P → ↥(cube n R) := fun x => ⟨x.val.vec, mem_cube.mpr (mem_box.mp (sub x.property))⟩
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (Motion.ext ((all _ (h x.property)).trans (all _ (h y.property)).symm)
        (congrFun (congrArg Subtype.val e)))
    simpa using Fintype.card_le_of_injective f inj
  push Not at all
  obtain ⟨s, hs, ne⟩ := all
  have ex : ∃ i, s.rot i ≠ i := by
    by_contra! h
    exact ne (Equiv.ext h)
  obtain ⟨i, hi⟩ := ex
  let e := Fintype.equivFin (Perm (Fin n))
  let code := fun p => ((e p).val : ℤ) - R
  let f := fun x : Motion n => fun j => if i = j then code x.rot else x.vec j
  have ok (x : ↥P) : f x ∈ cube n R := by
    apply mem_cube.mpr
    intro j
    by_cases q : i = j
    · have a : (e x.val.rot).val < n.factorial := (e x.val.rot).isLt.trans_eq (by simp
        [Fintype.card_perm])
      simp only [f, q, ite_true, code]
      omega
    simpa only [f, ite_eq_right q] using mem_box.mp (sub x.property) j
  let g : ↥P → ↥(cube n R) := fun x => ⟨f x, ok x⟩
  have inj : Function.Injective g := by
    intro x y a
    have t : f x = f y := congrArg Subtype.val a
    have r : x.val.rot = y.val.rot := by
      have u : code x.val.rot = code y.val.rot := by
        simpa only [f, ite_eq_left rfl] using congrFun t i
      change ((e x.val.rot).val : ℤ) - R = ((e y.val.rot).val : ℤ) - R at u
      exact e.injective (Fin.ext (by omega))
    have fixed' (j) (hj : i ≠ j) : x.val.vec j = y.val.vec j := by
      simpa only [f, ite_eq_right hj] using congrFun t j
    apply Subtype.ext
    apply Motion.ext r
    intro j
    by_cases ij : i = j
    · subst j
      have b := in_fibre I (h x.property) (h y.property) r hs i
      rw [fixed' _ (Ne.symm hi), sub_self, sub_eq_zero] at b
      exact b
    exact fixed' j ij
  simpa using Fintype.card_le_of_injective g inj

end BGT.Lattice
