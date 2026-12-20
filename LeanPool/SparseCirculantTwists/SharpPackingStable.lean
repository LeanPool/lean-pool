/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpPackingPhase

/-! The extremal packing has a strictly stable nonzero twist. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap.Orbit
open Lower Real Finset
variable {n d : ℕ} [NeZero n]

/-- The first `d` powers of four as jumps modulo `n`. -/
def generators (n d : ℕ) : Finset (ZMod n) :=
  (range d).image fun i => (4: ZMod n) ^ i

omit [NeZero n] in
private theorem power_size (hn : 3 * n = 2 * 4 ^ d + 1) {i : ℕ} (hi : i ∈ range d) :
    2 * (4 : ℕ) ^ i < n := by
  have h : (4 : ℕ) ^ (i + 1) ≤ 4 ^ d := Nat.pow_le_pow_right (by decide) (mem_range.mp hi)
  rw [pow_succ] at h
  omega

omit [NeZero n] in
private theorem power_val (hn : 3 * n = 2 * 4 ^ d + 1) {i : ℕ} (hi : i ∈ range d) :
    ((4: ZMod n) ^ i).val = 4 ^ i := by
  have h := power_size hn hi
  rw [show (4: ZMod n) ^ i = (↑(4 ^ i: ℕ): ZMod n) by norm_num, ZMod.val_natCast_of_lt (by omega)]

omit [NeZero n] in
private theorem inj (hn : 3 * n = 2 * 4 ^ d + 1) :
    Set.InjOn (fun i => (4: ZMod n) ^ i) (range d) := by
  intro i hi j hj he
  have h := congrArg ZMod.val he
  rw [power_val hn hi, power_val hn hj] at h
  exact (pow_right_strictMono₀ (by decide : 1 < (4 : ℕ))).injective h

omit [NeZero n] in
private theorem small (hn : 3 * n = 2 * 4 ^ d + 1) {a : ZMod n} (ha : a ∈ generators n d) :
    a ≠ 0 ∧ 2 * a.val < n := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  rw [Ne, ← ZMod.val_eq_zero, power_val hn hi]
  exact ⟨by positivity, power_size hn hi⟩

private theorem disj (hn : 3 * n = 2 * 4 ^ d + 1) :
    Disjoint (generators n d) ((generators n d).image Neg.neg) := by
  rw [disjoint_left]
  intro a ha hb₀
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hb₀
  have ⟨h1, h2⟩ := small hn hb
  have h3 := (small hn ha).2
  rw [ZMod.neg_val, ite_eq_right h1] at h3
  omega

private theorem neigh (hn : 3 * n = 2 * 4 ^ d + 1) :
    (circulant (generators n d)).neighborFinset 0 =
      generators n d ∪ (generators n d).image Neg.neg := by
  ext a
  rw [mem_jumps, mem_union]
  constructor
  · rintro ⟨_, h|h⟩
    · exact Or.inr (mem_image.mpr ⟨-a, h, neg_neg a⟩)
    · exact Or.inl h
  · rintro (h|h)
    · exact ⟨(small hn h).1, Or.inr h⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      exact ⟨neg_ne_zero.mpr (small hn hb).1, Or.inl (by rwa [neg_neg])⟩

theorem degree (hn : 3 * n = 2 * 4 ^ d + 1) (u : ZMod n) :
    (circulant (generators n d)).degree u = 2 * d := by
  rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, neigh hn,
    card_union_of_disjoint (disj hn), card_image_of_injective _ neg_injective,
    generators, card_image_of_injOn (inj hn), card_range, two_mul]

theorem connected (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    (circulant (generators n d)).Connected := by
  have hu := (param hd hn).1
  let : Fact (1 < n) := ⟨by omega⟩
  let : NeZero (1: ZMod n) := ⟨one_ne_zero⟩
  apply connected_of_one
  exact mem_image.mpr ⟨0, mem_range.mpr (by omega), pow_zero _⟩

private theorem modes (hn : 3 * n = 2 * 4 ^ d + 1) (p k : ZMod n) :
    modeSum (generators n d) p k =
      2*∑ i ∈ range d, cos (twist p (4 ^ i)) * (1 - cos (twist k (4 ^ i))) := by
  unfold modeSum
  rw [neigh hn, sum_union (disj hn), sum_image neg_injective.injOn]
  simp only [cos_neg_jump, generators, sum_image (inj hn), two_mul]

omit [NeZero n] in
theorem center_ne (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    (center n: ZMod n) ≠ 0 := by
  have h := param hd hn
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt h.2.2.2.1]
  exact h.2.2.1.ne'

theorem stable (hd : 3 ≤ d) (hn : 3 * n = 2 * 4 ^ d + 1) :
    Stable (generators n d) (↑(center n)) := by
  rw [stable_iff_modes]
  intro k hk
  rw [modes hn]
  apply mul_pos (by norm_num)
  let p := (center n : ZMod n)
  let f (i : ℕ) := cos (twist p (4 ^ i)) * (1 - cos (twist k (4 ^ i)))
  change (0 : ℝ)<∑ i ∈ range d, f i
  have h0 : -(3 / 40: ℝ) ≤ f 0 := by
    unfold f
    rw [pow_zero]
    have hl : 0 ≤ 1 - cos (twist k 1) := sub_nonneg.mpr (cos_le_one _)
    have hu := neg_one_le_cos (twist k 1)
    have h := mul_le_mul_of_nonneg_right (center_loss hd hn) hl
    unfold p
    linarith only [h, hu]
  have hnneg : ∀ j ∈ range (d - 1), 0 ≤ f (j + 1) := by
    intro j hj
    have ht := tail_cos hd hn j (mem_range.mp hj)
    exact mul_nonneg (le_trans (by norm_num) ht) (sub_nonneg.mpr (cos_le_one _))
  obtain ⟨i, hi, hu⟩ := separated_tail hd hn k hk
  have hi' : 5 / 8 * (1 / 8: ℝ) ≤ f (i + 1) :=
    mul_le_mul (tail_cos hd hn i hi) (mode_drop _ hu) (by norm_num)
      (le_trans (by norm_num) (tail_cos hd hn i hi))
  have hs : 5 / 8 * (1 / 8: ℝ) ≤ ∑ j ∈ range (d - 1), f (j + 1) :=
    hi'.trans (single_le_sum (f := fun j => f (j + 1)) hnneg (mem_range.mpr hi))
  rw [show d = d - 1 + 1 by omega, sum_range_succ']
  linarith only [hs, h0]

end Twist.RootGap.Orbit
