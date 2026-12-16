/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapSeries

/-! Packing the digits from successive descents into one ambient ball. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T U : Finset G}
variable {u L : ℕ}


/-- The word radius used for the packing argument after `n` recursive steps. -/
def radius (u L n : ℕ) := L ^ 24 * (2 * cost u) ^ n

theorem radius_cap (h : Scale u L) {n : ℕ} (hn : n ≤ u + 1) : radius u L n ≤ L ^ 28 := by
  have p : 0 < 2 * cost u := by unfold cost; positivity
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right p hn).trans h.total)).trans
    ((pow_succ L 24).symm.le.trans (Nat.pow_le_pow_right h.lp (by decide)))

theorem radius_add (u L n : ℕ) :
    L ^ 24 + cost u * radius u L n ≤ radius u L (n + 1) := by
  have p : 0 < cost u := by unfold cost; positivity
  have v : 1 ≤ (2 * cost u) ^ n := Nat.one_le_pow _ _ (by positivity)
  have w : L ^ 24 ≤ cost u * radius u L n :=
    (Nat.le_mul_of_pos_right _ v).trans (Nat.le_mul_of_pos_left _ p)
  calc
    _ ≤ 2 * (cost u * radius u L n) := by omega
    _ = _ := by unfold radius; rw [pow_succ (2 * cost u) n]; ring

theorem digit_bound (h : Scale u L) (s : Alphabet S) (t : Alphabet T)
    (sub : T ⊆ S ^ (cost u)) (d : Digit S T L) {n : ℕ} (hn : n ≤ u + 1) :
    L * (T ^ (radius u L n)).card ≤ (S ^ (radius u L (n + 1))).card := by
  obtain ⟨f, hf, sep⟩ := d
  let A := (univ : Finset (Fin L)) ×ˢ (T ^ (radius u L n))
  let F := fun w : Fin L × G => f w.1 * w.2
  have inj : Set.InjOn F A := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy e
    have xi := t.pad (mem_product.mp hx).2 (radius_cap h hn)
    have yi := t.pad (mem_product.mp hy).2 (radius_cap h hn)
    change f i * x = f j * y at e
    obtain rfl := sep i j x xi y yi e
    exact Prod.ext rfl (mul_left_cancel e)
  have inc : A.image F ⊆ S ^ (radius u L (n + 1)) := by
    intro w hw
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_image.mp hw
    exact mem_power_le s.unit (hf i) (flatten sub (mem_product.mp hx).2) (radius_add _ _ _)
  have c := card_le_card inc
  rw [card_image_of_injOn inj] at c
  simpa only [A, card_product, card_univ, Fintype.card_fin] using c

/-- At each step either a finite subgroup is reached, or a full digit is gained.
The recursive calls only change generator lengths. -/
theorem descend_or_pack (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u)
    (n p : ℕ) (le : p + n ≤ u + 1) (t : Alphabet T) (sub : T ⊆ S ^ ((cost u) ^ p)) :
    (∃ i ≤ n * (u + 1), Series (S ^ L) i (gen T)) ∨ L ^ n ≤ (T ^ (radius u L n)).card := by
  induction n generalizing p T with
  | zero =>
    right
    rw [pow_zero]
    exact card_pos.mpr ⟨_, one_mem_pow t.unit⟩
  | succ n ih =>
    by_cases fin : Finite (gen T)
    · exact Or.inl ⟨0, Nat.zero_le _, Series.start fin⟩
    have cap (j : ℕ) (hj : j ≤ u + 1) : cost u ^ j ≤ L := by
      exact ((Nat.pow_le_pow_left (by omega : cost u ≤ 2 * cost u) _).trans
        (Nat.pow_le_pow_right (by unfold cost; positivity) hj)).trans h.total
    have room : T ^ (cost u) ⊆ S ^ L :=
      flatten_le s.unit sub ((pow_succ _ p).symm.le.trans (cap _ (by omega)))
    have active : (T ^ (L ^ Walks.walkVolumeExponent)).card ≤ L ^ u := by
      have lim : cost u ^ p * L ^ Walks.walkVolumeExponent ≤ L ^ growthVolumeExponent :=
        (Nat.mul_le_mul_right _ (cap p (by omega))).trans
          ((pow_succ' _ Walks.walkVolumeExponent).symm.le.trans (Nat.pow_le_pow_right h.lp (by
              decide)))
      exact (card_le_card (flatten_le s.unit sub lim)).trans vol
    obtain ⟨U, ut, a, d, g⟩ := descend h t ⟨fin⟩ active room
    have us : U ⊆ S ^ ((cost u) ^ (p + 1)) := by rw [pow_succ]; exact ut.trans (flatten sub)
    rcases ih (p + 1) (by omega) a us with ⟨i, hi, e⟩|pack
    · exact Or.inl ⟨_, by rw [Nat.succ_mul]; exact Nat.add_le_add_right hi _, g i e⟩
    right
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ pack).trans (digit_bound h t a ut d (by omega))

theorem short_series (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u) :
    ∃ i ≤ (u + 1) ^ 2, Series (S ^ L) i (gen S) := by
  rw [sq]
  apply (descend_or_pack h s vol (u + 1) 0 (by omega) s (by simp)).resolve_right
  have bound : radius u L (u + 1) ≤ L ^ growthVolumeExponent :=
    (radius_cap h le_rfl).trans (Nat.pow_le_pow_right h.lp (by decide))
  exact fun bad => (Nat.pow_lt_pow_right (by have := h.large; omega : 1 < L)
    (Nat.lt_succ_self u)).not_ge
      (bad.trans ((card_le_card (pow_subset_pow_right s.unit bound)).trans vol))

end BGT.Gap
