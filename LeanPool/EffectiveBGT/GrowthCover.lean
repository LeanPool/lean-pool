/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GrowthBalls

/-! # Growth cover in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Balls
open scoped Pointwise
open Finset
variable {G : Type} [Group G] [DecidableEq G] {A : Finset G}

open Classical in
/-- A maximal family of disjoint left translates of A with centers
in A⁴ covers A⁴ when the translates are enlarged to translates of A². -/
theorem centers (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) {K : ℝ}
    (bound : ((A ^ 5).card : ℝ) ≤ K * A.card) :
    ∃ B ⊆ A ^ 4, B.card ≤ ⌊K⌋₊ ∧ A ^ 4 ⊆ B * A ^ 2 := by
  let ok := fun B : Finset G =>
    ∀ x ∈ B, ∀ y ∈ B, ∀ u ∈ A, ∀ v ∈ A, x * u = y * v → x = y
  let F := (A ^ 4).powerset.filter ok
  have empty : ∅ ∈ F := by simp [F, ok]
  obtain ⟨B, hB, maximal⟩ := exists_max_image F Finset.card ⟨_, empty⟩
  have sub := mem_powerset.mp (mem_filter.mp hB).1
  have dis := (mem_filter.mp hB).2
  have into (w : ↥B × ↥A) : w.1.val * w.2.val ∈ A ^ 5 := by
    rw [pow_succ A 4]
    exact mul_mem_mul (sub w.1.property) w.2.property
  let f : ↥B × ↥A → ↥(A ^ 5) := fun w => ⟨_, into w⟩
  have inj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    have e : x.val * u.val = y.val * v.val := congrArg Subtype.val h
    have t : x = y := Subtype.ext (dis _ x.property _ y.property _ u.property _ v.property e)
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at card
  refine ⟨B, sub, Nat.le_floor ?_,?_⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr ⟨_, one⟩) : (0 : ℝ) < A.card)
    exact (by exact_mod_cast card : (B.card : ℝ) * A.card ≤ (↑(A ^ 5).card : ℝ)).trans bound
  intro x hx
  by_contra out
  have away (y : G) (hy : y ∈ B) (u : G) (hu : u ∈ A) (v : G) (hv : v ∈ A)
      (e : x * u = y * v) : False := by
    apply out
    rw [sq]
    exact Finset.mem_mul.mpr ⟨y, hy, v * u⁻¹, mul_mem_mul hv (sym u hu), by
      rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
  have fresh : x ∉ B := fun b => away x b _ one _ one rfl
  have more : insert x B ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),?_⟩
    intro y hy z hz u hu v hv e
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · rfl
    · exact (away _ b _ hu _ hv e).elim
    · exact (away _ a _ hv _ hu e.symm).elim
    exact dis _ a _ b _ hu _ hv e
  have t := maximal _ more
  rw [card_insert_of_notMem fresh] at t
  omega

open Classical in
theorem square_cover (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) {K : ℝ}
    (bound : ((A ^ 5).card : ℝ) ≤ K * A.card) :
    ∃ X : Finset G, (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ X ⊆ (A ^ 2) ^ 3 ∧
      X.card ≤ 2*⌊K⌋₊+1 ∧ (A ^ 2) ^ 2 ⊆ X * A ^ 2 := by
  obtain ⟨B, sub, c, cover⟩ := centers one sym bound
  let X := insert (1 : G) (B ∪ B⁻¹)
  have incl : B ⊆ X := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  refine ⟨X, mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | b
    · simp [X]
    rcases mem_union.mp b with bx|bx
    · exact mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨_, bx, rfl⟩))
    obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp bx
    rw [inv_inv]
    exact incl hy
  · rw [← pow_mul]
    apply Finset.Subset.trans _ (pow_subset_pow_right one (by decide : 4 ≤ 2 * 3))
    intro x hx
    rcases mem_insert.mp hx with rfl | b
    · exact one_mem_pow one
    rcases mem_union.mp b with bx|bx
    · exact sub bx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp bx
    exact symmetric sym 4 y (sub hy)
  · apply (card_insert_le _ _).trans
    have b := Finset.card_union_le B B⁻¹
    rw [Finset.card_inv] at b
    omega
  rw [← pow_mul]
  exact cover.trans (Finset.mul_subset_mul incl (Finset.Subset.refl _))

end BGT.Balls
