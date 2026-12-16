/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Popular

/-! # Difference growth in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Freiman
open scoped Pointwise
open Finset
variable {G : Type} [Group G] [DecidableEq G] {A B : Finset G} {k : ℕ}

/-- One step of the tuple count. For a fixed expression x s y, each
factorization s = u v gives a different pair (x u, v y) with product x s y. -/
theorem insert_difference (A X : Finset G) (k : ℕ) :
    (X * popular A k * A⁻¹).card * A.card ≤
      2 * k ^ 2 * ((X * A⁻¹).card * (A * A⁻¹).card) := by
  let T := X * popular A k * A⁻¹
  let W := (X * A⁻¹) ×ˢ (A * A⁻¹)
  let f := fun z : G × G => z.1 * z.2
  have split (t : G) (ht : t ∈ T) :
      A.card ≤ 2 * k ^ 2 * (W.filter (fun z => f z = t)).card := by
    obtain ⟨w, hw, y, hy, rfl⟩ := Finset.mem_mul.mp ht
    obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_mul.mp hw
    apply (mem_filter.mp hs).2.trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun z => (x * z.1, z.2 * y))
    · intro z hz
      obtain ⟨⟨u, v⟩, e⟩ := mem_reps.mp hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hx u, mul_mem_mul v hy⟩,?_⟩
      simp only [f, ← e, mul_assoc]
    rintro ⟨u, v⟩ _ ⟨a, b⟩ _ h
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_right_cancel (congrArg Prod.snd h))
  have b := sum_le_sum (s := T) split
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at b
  apply b.trans
  rw [← card_product]
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

theorem sandwich (ha : A.Nonempty) (small : (A * A⁻¹).card ≤ k ^ 2 * A.card) (m : ℕ) :
    (A * popular A k ^ m * A⁻¹).card ≤ k ^ 2 * (2 * k ^ 4) ^ m * A.card := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    apply Nat.le_of_mul_le_mul_right _ ha.card_pos
    apply (insert_difference A (A * popular A k ^ m) k).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih small)).trans
    ring_nf
    exact le_rfl

theorem endpoints (ha : A.Nonempty) (small : (A * A⁻¹).card ≤ k ^ 2 * A.card) (m : ℕ) :
    let S := popular A k
    let N := k ^ 2 * (2 * k ^ 4) ^ m * A.card
    (S ^ m).card ≤ N ∧ (A * S ^ m).card ≤ N ∧ (S ^ m * A⁻¹).card ≤ N := by
  have b := sandwich ha small m
  have left := (card_le_card_mul_right ha.inv).trans b
  rw [mul_assoc] at b
  exact ⟨(card_le_card_mul_left ha).trans left, left, (card_le_card_mul_left ha).trans b⟩

end BGT.Freiman
