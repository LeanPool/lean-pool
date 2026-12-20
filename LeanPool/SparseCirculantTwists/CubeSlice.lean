/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Additive
public import LeanPool.SparseCirculantTwists.GadgetGraph

/-! Integer slicing bound for a strict packing in the cyclic grid.
The recurrence is the radix - four case of Polak and Schrijver, as reported
in Sven C. Polak's thesis (2019), Proposition 9.3.2, equation (9.15). -/

@[expose] public section

noncomputable section
namespace Twist.Slice
open Finset Lower
variable {n : ℕ} [NeZero n]

/-- Select the residues whose phase after multiplying by `a` and shifting by `x` lies in the
initial quarter interval. -/
def sliceAt (A : Finset (ZMod n)) (a x : ZMod n) :=
  A.filter fun p => (x + p * a).val < n / 4 + 1

omit [NeZero n] in
/-- Every pair of distinct residues in `A` is separated by a strict quarter turn in some
coordinate from `s`. -/
def Fits (s A : Finset (ZMod n)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ a ∈ s, 1 / 4 < rho ((p - q) * a)

theorem size_sum (A : Finset (ZMod n)) (a : ZMod n) :
    (∑ x, (sliceAt A a x).card) = A.card * (n / 4 + 1) := by
  have hl : n / 4 + 1 ≤ n := by have := NeZero.pos n; omega
  have he (x : ZMod n) :
      ((sliceAt A a x).card: ℝ) = ∑ p ∈ A, window (n / 4 + 1) (x + p * a) := by
    simp only [sliceAt, window, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hx (p : ZMod n) : (∑ x, window (n / 4 + 1) (x + p * a)) = ((n / 4 + 1: ℕ): ℝ) :=
    (Equiv.sum_comp (Equiv.addRight (p * a)) (window (n:=n) (n / 4 + 1))).trans (window_sum hl)
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_sum, Nat.cast_mul]
  simp_rw [he]
  rw [sum_comm]
  simp only [hx, sum_const, nsmul_eq_mul]

private theorem close {x y : ZMod n} (hx : x.val < n / 4 + 1) (hy : y.val < n / 4 + 1) :
    rho (x - y) ≤ 1 / 4 := by
  have h (z : ZMod n) (hz : 4 * z.val ≤ n) : rho z ≤ 1 / 4 := by
    rw [rho, div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)]
    have hv : (4 : ℝ) * (min z.val (n - z.val): ℕ) ≤ n :=
      by exact_mod_cast (show 4 * min z.val (n - z.val) ≤ n by omega)
    linarith
  rcases le_total y.val x.val with e|e
  · apply h
    rw [ZMod.val_sub e]
    omega
  · rw [← rho_neg, neg_sub]
    apply h
    rw [ZMod.val_sub e]
    omega

theorem inherited {A s : Finset (ZMod n)} {a : ZMod n}
    (h : Fits (insert a s) A) (x : ZMod n) : Fits s (sliceAt A a x) := by
  intro p hp q hq hne
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  obtain ⟨hq, hq'⟩ := mem_filter.mp hq
  obtain ⟨b, hb, hh⟩ := h p hp q hq hne
  rcases mem_insert.mp hb with rfl|hb
  · have he := close hp' hq'
    rw [add_sub_add_left_eq_sub, ← sub_mul] at he
    exact False.elim (not_lt_of_ge he hh)
  exact ⟨b, hb, hh⟩

private theorem thirds (d : ℕ) : ∃ m : ℕ, 2 * 4 ^ d + 1 = 3 * m ∧ 0 < m := by
  induction d with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ d ih =>
    obtain ⟨m, he, hm⟩ := ih
    rw [pow_succ]
    exact ⟨4 * m - 1, by omega, by omega⟩

theorem strict_packing {s A : Finset (ZMod n)} (h : Fits s A) :
    3 * A.card ≤ 2 * 4 ^ s.card + 1 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have ha : A.card ≤ 1 := Finset.card_le_one.mpr (by
      intro p hp q hq
      by_contra he
      obtain ⟨a, ha, _⟩ := h p hp q hq he
      simp at ha)
    simpa using ha
  | @insert a s ha ih =>
    obtain ⟨m, he, hm⟩ := thirds s.card
    have hsum : A.card * (n / 4 + 1) ≤ n * m := by
      rw [← size_sum A a]
      calc
        _ ≤ ∑ _x : ZMod n, m := sum_le_sum fun x _ => by
          have hu := ih (inherited h x)
          omega
        _ = _ := by simp [ZMod.card]
    have hlt : A.card < 4 * m := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (n / 4 + 1))
      rw [mul_right_comm 4 m]
      exact lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_right (by omega) hm)
    rw [card_insert_of_notMem ha, pow_succ]
    omega

theorem strict_orbit {s : Finset (ZMod n)}
    (h : ∀ p : ZMod n, p ≠ 0 → ∃ a ∈ s, 1 / 4 < rho (p * a)) :
    3 * n ≤ 2 * 4 ^ s.card + 1 := by
  have hf : Fits s univ := fun p _ q _ hne => h (p - q) (sub_ne_zero.mpr hne)
  simpa only [card_univ, ZMod.card] using strict_packing hf

end Twist.Slice
