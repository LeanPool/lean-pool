/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Decimal

/-!
# A cyclic family with ratio 8 / log₂(101)

Twisting consecutive levels by a factor of 3 changes the way an active
mode propagates down the lower levels. This module establishes the graph
and its exact jump sum independently of that choice of mode.
-/

@[expose] public section

noncomputable section
namespace Twist

/-- Place value for position `j` in the base-101 construction of length `m`. -/
def level101 (m j : ℕ) : ℕ := 101 ^ j * 3 ^ (m - 1 - j)

/-- Multipliers used at each place of the base-101 jump construction. -/
def digits101 : Finset ℕ := {1, 3, 10, 30}

/-- Jump residues obtained from all base-101 places and their four multipliers. -/
def block101 (m : ℕ) : Finset (ZMod (101 ^ m)) :=
  (Finset.range m ×ˢ digits101).image fun w =>
    ((w.2 * level101 m w.1 : ℕ) : ZMod (101 ^ m))

section Graph
variable {m : ℕ}

private theorem level_positive (m i : ℕ) : 0 < level101 m i := by
  unfold level101
  positivity

private theorem level_next {i : ℕ} (hi : i + 1 < m) :
    level101 m i * 101 = level101 m (i + 1) * 3 := by
  unfold level101
  rw [show m - 1 - i = m - 1 - (i + 1) + 1 by omega, pow_succ, pow_succ]
  ring

private theorem level_lt {i j : ℕ} (hij : i < j) (hj : j < m) :
    30 * level101 m i < level101 m j := by
  induction j, hij using Nat.le_induction with
  | base =>
    change 30 * level101 m i < level101 m (i + 1)
    linarith only [level_next hj, level_positive m i]
  | succ j h ih =>
    have hh := level_next hj
    have hl := ih (by omega)
    change 30 * level101 m i < level101 m (j + 1)
    linarith only [hh, hl, level_positive m i]

private theorem digit_bounds {c : ℕ} (hc : c ∈ digits101) : 1 ≤ c ∧ c ≤ 30 := by
  simp only [digits101, Finset.mem_insert, Finset.mem_singleton] at hc
  omega

private theorem block_bounds {i c : ℕ} (hi : i < m) (hc : c ∈ digits101) :
    0 < c * level101 m i ∧ 2 * (c * level101 m i) < 101 ^ m := by
  have ⟨h₁, h₂⟩ := digit_bounds hc
  have hp := level_positive m i
  have hl : level101 m i ≤ (101 : ℕ) ^ (m - 1) := by
    unfold level101
    calc
      _ ≤ 101 ^ i * 101 ^ (m - 1 - i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hm : (101 : ℕ) ^ m = 101 ^ (m - 1) * 101 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hb := Nat.mul_le_mul_right (level101 m i) h₂
  exact ⟨Nat.mul_pos h₁ hp, by omega⟩

private theorem block_inj (m : ℕ) :
    Set.InjOn (fun w : ℕ × ℕ => ((w.2 * level101 m w.1 : ℕ) : ZMod (101 ^ m)))
      ↑(Finset.range m ×ˢ digits101) := by
  rintro ⟨i, c⟩ hi ⟨j, d⟩ hj h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hi hj
  have he := congrArg ZMod.val h
  dsimp only at he
  have hi' := block_bounds hi.1 hi.2
  have hj' := block_bounds hj.1 hj.2
  rw [ZMod.val_natCast_of_lt (by omega : c * level101 m i < 101 ^ m),
    ZMod.val_natCast_of_lt (by omega : d * level101 m j < 101 ^ m)] at he
  have hle (x y a b : ℕ) (hxy : x < y) (hy : y < m)
      (ha : a ∈ digits101) (hb : b ∈ digits101) :
      a * level101 m x < b * level101 m y := by
    have hu := Nat.mul_le_mul_right (level101 m x) (digit_bounds ha).2
    have hl := Nat.mul_le_mul_right (level101 m y) (digit_bounds hb).1
    exact hu.trans_lt ((level_lt hxy hy).trans_le (by simpa using hl))
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((hle i j c d hlt hj.1 hi.2 hj.2).ne he)
  · have hcd := Nat.eq_of_mul_eq_mul_right (level_positive m i) he
    rw [hcd]
  · exact False.elim ((hle j i d c hgt hi.1 hj.2 hi.2).ne he.symm)

private theorem block101_val {a : ZMod (101 ^ m)} (ha : a ∈ block101 m) :
    a ≠ 0 ∧ 2 * a.val < 101 ^ m := by
  obtain ⟨⟨i, c⟩, hi, rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_product, Finset.mem_range] at hi
  have h := block_bounds hi.1 hi.2
  dsimp only
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega : c * level101 m i < 101 ^ m)]
  exact ⟨h.1.ne', h.2⟩

private theorem block101_disjoint (m : ℕ) :
    Disjoint (block101 m) ((block101 m).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
  have ⟨hne, hlt⟩ := block101_val hb
  have h := (block101_val ha).2
  rw [ZMod.neg_val, ite_eq_right hne] at h
  omega

private theorem block101_jumps (m : ℕ) :
    (circulant (block101 m)).neighborFinset 0 =
      block101 m ∪ (block101 m).image Neg.neg := by
  ext a
  rw [mem_jumps, Finset.mem_union]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inr (Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩)
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨(block101_val h).1, Or.inr h⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact ⟨neg_ne_zero.mpr (block101_val hb).1, Or.inl (by rwa [neg_neg])⟩



theorem block101_degree (m : ℕ) (u : ZMod (101 ^ m)) :
    (circulant (block101 m)).degree u = 8 * m := by
  rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, block101_jumps,
    Finset.card_union_of_disjoint (block101_disjoint m),
    Finset.card_image_of_injective _ neg_injective, block101,
    Finset.card_image_of_injOn (block_inj m), Finset.card_product, Finset.card_range,
    show digits101.card = 4 by decide]
  omega

theorem unit_three101 (m : ℕ) : IsUnit (3 : ZMod (101 ^ m)) := by
  have h : Nat.Coprime 3 (101 ^ m) := (by decide : Nat.Coprime 3 101).pow_right m
  simpa using (ZMod.isUnit_iff_coprime 3 (101 ^ m)).2 h

theorem block101_connected (hm : 1 ≤ m) : (circulant (block101 m)).Connected := by
  let a : ZMod (101 ^ m) := 3 ^ (m - 1)
  have ha : a ∈ block101 m := by
    refine Finset.mem_image.mpr ⟨(0, 1), ?_, ?_⟩
    · simpa [digits101] using (show 0 < m from hm)
    · simp [level101, a]
  have hu : IsUnit a := (unit_three101 m).pow _
  have hn : 1 < (101 : ℕ) ^ m := one_lt_pow₀ (by decide) (by omega)
  let : Fact (1 < (101 : ℕ) ^ m) := ⟨hn⟩
  have hne := hu.ne_zero
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have aux (k : ℕ) : (circulant (block101 m)).Reachable 0 ((k : ZMod (101 ^ m)) * a) := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [circulant, SimpleGraph.fromRel_adj]
      exact ⟨by simp [hne], Or.inr (by simpa using ha)⟩
  intro v
  obtain ⟨u, he⟩ := hu
  have h := aux (v * ↑(u⁻¹)).val
  rw [ZMod.natCast_zmod_val, ← he, mul_assoc, Units.inv_mul, mul_one] at h
  exact h

theorem block101_sum (f : ZMod (101 ^ m) → ℝ) (hf : ∀ a, f (-a) = f a) :
    (∑ a ∈ (circulant (block101 m)).neighborFinset 0, f a) =
    2 * ∑ i ∈ Finset.range m, ∑ c ∈ digits101, f (↑c * ↑(level101 m i)) := by
  rw [block101_jumps, Finset.sum_union (block101_disjoint m),
    Finset.sum_image neg_injective.injOn]
  simp only [hf, ← two_mul]
  rw [block101, Finset.sum_image (block_inj m), Finset.sum_product]
  simp only [Nat.cast_mul]

end Graph
end Twist
