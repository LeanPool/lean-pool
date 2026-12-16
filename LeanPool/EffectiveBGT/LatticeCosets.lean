/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LatticeBox
public import LeanPool.EffectiveBGT.LatticeFixed

/-! A sharp factorial count for the lattice example. If a coordinate
is moved, translations along that axis give distinct left cosets.
Otherwise all pure permutations give distinct left cosets. -/

@[expose] public noncomputable section
namespace BGT.Lattice
open Equiv Finset
open scoped Pointwise

variable {n R : ℕ} {a : Motion n} {H : Subgroup (Motion n)}
  {I : Subgroup H} {i : Fin n}

open Classical in
/-- The lattice vector with value `k` in coordinate `i` and zero elsewhere. -/
def axis (i : Fin n) (k : ℕ) := fun j => if i = j then (k : ℤ) else 0

open Classical in
theorem on_axis (i : Fin n) (k : ℕ) (hk : k ≤ R) : trans (axis i k) ∈ box n R := by
  apply mem_box.mpr
  intro j
  rw [vec_trans, axis]
  split <;> omega

open Classical in
theorem separates (I : Subgroup H) [I.Normal] [Finite I] [Group.IsNilpotent (H ⧸ I)]
    (ha : a ∈ H) (hi : a.rot i ≠ i) {k l : ℕ}
    (eq : (QuotientGroup.mk (trans (axis i k)) : Motion n ⧸ H) =
      QuotientGroup.mk (trans (axis i l))) : k = l := by
  have v := QuotientGroup.eq.mp eq
  rw [trans_inv, trans_mul] at v
  have z := congrFun (fixed I ha v) (a.rot i)
  simp [diff, axis, Ne.symm hi] at z
  omega

open Classical in
theorem cosets_lower (I : Subgroup H) [I.Normal] [Finite I] [Group.IsNilpotent (H ⧸ I)]
    (r : n.factorial ≤ R) :
    n.factorial ≤ ((box n R).image (QuotientGroup.mk (s := H))).card := by
  by_cases all : ∀ a ∈ H, a.rot = 1
  · let f : Perm (Fin n) → ↥((box n R).image (QuotientGroup.mk (s := H))) :=
      fun p => ⟨_, mem_image_of_mem _ (show perm p ∈ box n R from mem_box.mpr (by simp))⟩
    have inj : Function.Injective f := by
      intro p q eq
      have v : (QuotientGroup.mk (perm p) : Motion n ⧸ H) = QuotientGroup.mk (perm q) :=
        congrArg Subtype.val eq
      have m := all _ (QuotientGroup.eq.mp v)
      simpa [inv_mul_eq_one] using m
    simpa [Fintype.card_perm] using Fintype.card_le_of_injective f inj
  push Not at all
  obtain ⟨a, ha, ne⟩ := all
  have ex : ∃ i, a.rot i ≠ i := by
    by_contra! h
    exact ne (Equiv.ext h)
  obtain ⟨i, hi⟩ := ex
  let f : Fin n.factorial → ↥((box n R).image (QuotientGroup.mk (s := H))) :=
    fun k => ⟨_, mem_image_of_mem _ (on_axis i k.val (k.isLt.le.trans r))⟩
  have inj : Function.Injective f := fun _ _ e =>
    Fin.ext (separates I ha hi (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective f inj

open Classical in
/-- The subgroup of lattice motions with identity permutation part. -/
def translations (n : ℕ) : Subgroup (Motion n) where
  carrier := {a | a.rot = 1}
  one_mem' := rfl
  mul_mem' {x y} (hx : x.rot = 1) (hy : y.rot = 1) := by
    change (x * y).rot = 1
    rw [rot_mul, hx, hy, one_mul]
  inv_mem' {x} (hx : x.rot = 1) := by
    change x⁻¹.rot = 1
    rw [rot_inv, hx, inv_one]

open Classical in
theorem abelian (n : ℕ) : ∀ x y : translations n, x * y = y * x := by
  intro x y
  have a : x.val.rot = 1 := x.property
  have b : y.val.rot = 1 := y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  ext <;> simp [a, b, Equiv.Perm.one_def, add_comm]

open Classical in
theorem cosets_upper (n R : ℕ) :
    ((box n R).image (QuotientGroup.mk (s := translations n))).card ≤ n.factorial := by
  let f := fun p : Perm (Fin n) => (QuotientGroup.mk (perm p) : Motion n ⧸ translations n)
  have sub : (box n R).image (QuotientGroup.mk (s := translations n)) ⊆ univ.image f := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨t.rot, mem_univ _, QuotientGroup.eq.mpr ?_⟩
    change ((perm t.rot)⁻¹ * t).rot = 1
    simp
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Fintype.card_perm]))

end BGT.Lattice
