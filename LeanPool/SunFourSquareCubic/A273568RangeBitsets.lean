/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568RangePredicates
public import LeanPool.SunFourSquareCubic.A273568Data
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.NormNum

/-! # Soundness of finite square-sum bitsets -/

@[expose] public section

namespace Sun273568.D

lemma low_bit (n i : ℕ) : (low n).testBit i = true ↔ i < n := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

lemma radial_sound (a R j : ℕ) (ha : a < 3) (h : (radial a R).testBit j = true) :
    ∃ r : ℕ, r % 3 = a ∧ j = r ^ 2 / 3 := by
  induction R with
  | zero => simp [radial] at h
  | succ i ih =>
    rw [radial,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨3 * i + a,by omega,h.symm⟩

lemma clip (R n j : ℕ)
    (h : (getR R (n % 3) &&& low (n ^ 2 / 3 + 1)).testBit j = true) :
    ∃ r : ℕ, r % 3 = n % 3 ∧ j = r ^ 2 / 3 ∧ r ≤ n := by
  rw [Nat.testBit_and,Bool.and_eq_true,low_bit] at h
  have hr : getR R (n % 3) = radial (n % 3) R := by
    unfold getR
    split
    · next e => rw [e]
    split
    · next e => rw [e]
    rw [show n % 3 = 2 by omega]
  rw [hr] at h
  obtain ⟨r,e,rfl⟩ := radial_sound _ _ _ (by omega) h.1
  refine ⟨r,e,rfl,?_⟩
  by_contra! he
  have hb : r ^ 2 < n ^ 2 + 3 := by omega
  by_cases hh : n = 0
  · have : 3 ≤ r := by omega
    nlinarith
  · have h1 : 1 ≤ n := by omega
    have h2 : (n + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left he _
    nlinarith

/-- The slice data for the range bitsets construction. -/
def Slice (t z b : ℕ) := ∃ y s : ℕ, s + y=t ∧ b = 2 * s ^ 2 + y ^ 2 + z ^ 2

lemma complete_square (t z y r : ℕ) (hy : y ≤ t)
    (hr : 3 * y + r = 2 * t ∨ 3 * y = 2 * t + r) :
    Slice t z (term t z + r ^ 2 / 3) := by
  refine ⟨y,t - y,by omega,?_⟩
  let s := t - y
  have es : t = s + y := by dsimp [s]; omega
  have e : 3 * (2 * s ^ 2 + y ^ 2 + z ^ 2) = 2 * t ^ 2 + 3 * z ^ 2 + r ^ 2 := by
    rcases hr with hr|hr
    · have h : r + y = 2 * s := by omega
      rw [es]
      zify at h ⊢
      linear_combination -(r + 2 * s - y) * h
    · have h : r + 2 * s = y := by omega
      rw [es]
      zify at h ⊢
      linear_combination -(r + y - 2 * s) * h
  change term t z + r ^ 2 / 3 = 2 * s ^ 2 + y ^ 2 + z ^ 2
  unfold term
  omega

theorem strip_sound (B R t z b : ℕ) (h : (strip B R t z).testBit b = true) :
    Slice t z b := by
  simp only [strip,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hu,hh⟩ := h
  rw [Nat.testBit_and,Bool.and_eq_true] at hh
  have hh' := hh.1
  rw [Nat.testBit_or,Bool.or_eq_true] at hh'
  rcases hh' with hn|hp
  · obtain ⟨r,hr,e,hle⟩ := clip R (2 * t) _ hn
    rw [show b = term t z + r ^ 2 / 3 by omega]
    exact complete_square t z ((2 * t - r) / 3) r (by omega) (.inl (by omega))
  · obtain ⟨r,hr,e,hle⟩ := clip R t _ hp
    rw [show b = term t z + r ^ 2 / 3 by omega]
    exact complete_square t z ((2 * t + r) / 3) r (by omega) (.inr (by omega))

lemma rows_sound (B R m Z b : ℕ) (h : (rows B R m Z).testBit b = true) :
    ∃ z, Slice (m + 2 * z) z b := by
  induction Z with
  | zero => simp [rows] at h
  | succ z ih =>
    rw [rows,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih (fun hz => ⟨z,strip_sound _ _ _ _ _ hz⟩)

lemma make_sound (B R Z K M b : ℕ) (h : (make B R Z K M).testBit b = true) :
    ∃ m z, Slice (K * m ^ 3 + 2 * z) z b := by
  induction M with
  | zero => simp [make] at h
  | succ m ih =>
    rw [make,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih (fun hm => ⟨m,rows_sound _ _ _ _ _ hm⟩)

lemma unshift (a i b : ℕ) (h : (a <<< i).testBit b = true) :
    ∃ j, a.testBit j = true ∧ b = i + j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨b - i,h.2,by omega⟩

lemma tree_sound (a k i n : ℕ) (h : (tree a k i).testBit n = true) :
    ∃ b d : ℕ, a.testBit b = true ∧ n + 2 * i ^ 2 = b + 2 * d ^ 2 := by
  induction k generalizing i n with
  | zero => exact ⟨n,i,h,rfl⟩
  | succ k ih =>
    simp only [tree,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih i n h
    obtain ⟨j,hj,e⟩ := unshift _ _ _ h
    obtain ⟨b,d,hb,he⟩ := ih (i + 2 ^ k) j hj
    have le : i ^ 2 ≤ (i + 2 ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    exact ⟨b,d,hb,by omega⟩

lemma apply_mask (a b n : ℕ) (e : a &&& b = b) (h : b.testBit n = true) :
    a.testBit n = true := by
  have hh : (a &&& b).testBit n = true := by rw [e,h]
  rw [Nat.testBit_and,h,Bool.and_true] at hh
  exact hh

lemma tile_complete (p b k n : ℕ) (hn : n < p * 2 ^ k)
    (hb : b.testBit (n % p) = true) : (tile p b k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at hn
    rwa [Nat.mod_eq_of_lt hn] at hb
  | succ k ih =>
    simp only [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : n < p * 2 ^ k
    · exact .inl (ih n h hb)
    · have hl : p * 2 ^ k ≤ n := by omega
      rw [pow_succ,← mul_assoc] at hn
      exact .inr ⟨hl,ih _ (by omega) (by rwa [Nat.sub_mul_mod hl])⟩

lemma shifted (a k i n : ℕ)
    (h : ((tree a k i) <<< (2 * i ^ 2)).testBit n = true) :
    ∃ b d : ℕ, a.testBit b = true ∧ n = b + 2 * d ^ 2 := by
  obtain ⟨j,hj,e⟩ := unshift _ _ _ h
  obtain ⟨b,d,hb,he⟩ := tree_sound _ _ _ _ hj
  exact ⟨b,d,hb,by omega⟩

end Sun273568.D
