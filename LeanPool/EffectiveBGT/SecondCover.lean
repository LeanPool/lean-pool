/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.SecondIncrement

/-! A net obtained by packing translates of the first ratio set. Two
equal labels determine equal translations on the support. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S : Finset (Perm (Window L A))}
  {v : Window L A → ℝ} {u U B J : ℕ}

theorem Located.cover (V : Located h v) (hu : Size U) (s : Alphabet S)
    (size : Fintype.card (Window L A) ≤ 2 ^ (U ^ 100) * (sites h S).card)
    (acts : ∀ p ∈ S, Acts h p 4 16)
    (near : ∀ p ∈ S, len (jump v p) ≤ ρ U ^ 1710) : Nonempty (Cover v (region h) U) := by
  obtain ⟨Z, sub, c, meet⟩ := packed_fibres (region h)
    (show (sites h S).Nonempty from ⟨_, sites_one h s.unit⟩)
    (fun p x => p x) (fun p _ => p.injective) size
  refine ⟨Z, c,?_⟩
  intro p hp
  obtain ⟨q, hq, x, hx, y, hy, eq⟩ := meet _ hp
  obtain ⟨r, hr, rfl⟩ := mem_sites.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_sites.mp hy
  have a : Acts h (p * r) 8 4 := (mem_region.mp hp).mul (acts r hr)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have b : Acts h (q * t) 8 4 := (mem_region.mp (sub hq)).mul (acts t ht)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : atId h (p * r) = atId h (q * t) := congrArg Subtype.val eq
  have id : shift (p * r) *ᵥ v = shift (q * t) *ᵥ v := by
    apply shift_agree
    intro z hz
    have m := a.app z (V.loc _ hz)
    rw [e] at m
    exact Subtype.ext (L.unique m (b.app z (V.loc _ hz)))
  refine ⟨q, hq,?_⟩
  rw [jump_pair]
  apply (len_chain _ (shift (q * t) *ᵥ v) _).trans
  have z := hu.tiny (by decide : 20 < 1710)
  rw [len_comm, ← jump_pair, inv_mul_cancel_left, ← id, ← jump_pair, inv_mul_cancel_left]
  linarith only [near _ hr, near _ ht, z, pow_nonneg hu.rp.le 1710]

theorem Scales.find (C : Scales u B J U) (s : Alphabet S)
    (size : Fintype.card (Window L A) ≤ 2 ^ B * (sites h S).card) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * (a + 3 * J) ≤ 2 ^ u ∧
      2 * U ^ 3420 * (sites h (S ^ (a + 3 * J)) \ sites h (S ^ a)).card ≤ (sites h (S ^ a)).card
          := by
  let f (i : ℕ) := (sites h (S ^ (1 + i * (3 * J)))).card
  have mono : Monotone f := fun _ _ le =>
    card_le_card (image_mono _ (pow_subset_pow_right s.unit
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)))
  have init : f 0 = (sites h S).card := by simp [f]
  have pos : 0 < f 0 := init.symm ▸ card_pos.mpr ⟨_, sites_one h s.unit⟩
  have lim : f (B * (4 * U ^ 3420)) ≤ 2 ^ B * f 0 := by
    rw [init]
    exact (card_le_univ _).trans size
  obtain ⟨i, hi, z⟩ := incremental f pos mono C.pos (pow_pos C.second.pos 3420) lim
  refine ⟨1 + i * (3 * J), by omega,?_,?_⟩
  · rw [Nat.add_assoc, ← Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))
      C.increment
  rw [card_sdiff_of_subset (show sites h (S ^ (1 + i * (3 * J))) ⊆ sites h (S ^ (1 + i * (3 * J) +
      3 * J)) from
    image_mono _ (pow_subset_pow_right s.unit (Nat.le_add_right _ _))), Nat.add_assoc, ←
        Nat.succ_mul]
  exact z

end BGT.Root
