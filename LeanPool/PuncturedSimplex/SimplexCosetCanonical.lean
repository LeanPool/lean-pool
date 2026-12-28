/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetPunctures

/-! Canonical representatives and equality of the exact distances. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {r q : ℕ} {F : Finset V}

open Classical in
/-- The test uses only nonzero forms vanishing on the changed columns. -/
def eligible (g : I → V) (F : Finset V) : Prop :=
  F ⊆ univ.image g ∧ F.card ≤ 2 ∧
    ∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
      F.card ≤ ((missing g).filter fun x => b x ≠ 0).card

open Classical in
/-- The all-one word toggled at F. -/
def representative (g : I → V) (F : Finset V) (i : I) : ZMod 2 :=
  if g i ∈ F then 0 else 1

omit [Fintype V] [Fintype I] in
theorem representative_eq (g : I → V) (F : Finset V) : representative g F = encode g F 0 := by
  funext i
  simp [representative, encode]

/-- With two-flip control, the test and the geometric description agree. -/
theorem eligible_iff_mask (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    eligible g F ↔ F ∈ masks g := by
  have l : (missing g).card + 1 + 2 * q = Fintype.card I := by omega
  constructor
  · rintro ⟨inc, small, test⟩
    have far := (flip_reaches_iff pg l inc small (encode_iff g F 0)).mpr test
    obtain ⟨G, hG, a, eq⟩ := word_to_mask ((rule _).mp far)
    have same := (encode_unique pg len (mem_masks.mp hG).1 inc
      ((Nat.add_le_add (mask_small hG) small).trans wide) eq).1
    exact same ▸ hG
  · intro h
    have inc := (mem_masks.mp h).1
    have small := mask_small h
    exact ⟨inc, small, (flip_reaches_iff pg l inc small (encode_iff g F 0)).mp
      ((rule _).mpr (mask_to_word h 0))⟩

/-- Exactly one eligible set of columns represents any farthest coset. -/
theorem canonical_iff (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y)
    (S : Set (I → ZMod 2)) :
    S ∈ farCosets (code g) q ↔
      ∃! F, eligible g F ∧ translate (code g) (representative g F) = S := by
  rw [farCosets_code, cosets_eq g rule, mem_image]
  simp only [eligible_iff_mask pg len wide rule, translate_code, representative_eq, encoded_coset]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, ⟨hF, rfl⟩, ?_⟩
    rintro G ⟨hG, same⟩
    obtain ⟨a, e⟩ : encode g G 0 ∈ Set.range (encode g F) := same ▸ Set.mem_range_self _
    exact (masks_unique pg len wide hG hF e.symm).1
  · rintro ⟨F, ⟨hF, e⟩, _⟩
    exact ⟨F, hF, e⟩

theorem threshold_canonical (pg : projective g)
    (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r) (omitted : (missing g).card = r - 1)
    (S : Set (I → ZMod 2)) :
    S ∈ farCosets (code g) (2 ^ (r - 1) - r) ↔
      ∃! F, eligible g F ∧ translate (code g) (representative g F) = S := by
  have rule := (flip_threshold_complete pg rank hr omitted).2
  have len := (flip_threshold_len pg rank (by omega) omitted).1
  have bound : ∀ n : ℕ, 4 ≤ n → 2 * n + 8 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have h := bound r (by omega)
  have half : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  exact canonical_iff pg len (by omega) rule S

/-- Each word of a counted coset attains exactly the covering radius,
including those that need many changes from the unshifted all-one word. -/
theorem far_member_exact {C : Binary I} {S : Set (I → ZMod 2)}
    (rad : covering C q) (counted : S ∈ farCosets C q) {y : I → ZMod 2} (hy : y ∈ S) :
    (∀ x ∈ C, q ≤ separation x y) ∧ ∃ x ∈ C, separation x y = q := by
  classical
  obtain ⟨z, hz, rfl⟩ := mem_image.mp counted
  change y - z ∈ C at hy
  have far : ∀ x ∈ C, q ≤ separation x y := by
    intro x hx
    have e : separation (x - (y - z)) z = separation x y := by
      unfold separation
      congr 1
      apply filter_congr
      intro i _
      simp only [Pi.sub_apply, ne_eq, eq_sub_iff_add_eq, add_comm (z i), sub_add_cancel]
    rw [← e]
    exact (mem_filter.mp hz).2 _ (C.sub_mem hx hy)
  obtain ⟨x, hx, h⟩ := rad.1 y
  exact ⟨far, x, hx, le_antisymm h (far x hx)⟩

end
end ThreeWeight.General.IntegralWalsh.Farthest
