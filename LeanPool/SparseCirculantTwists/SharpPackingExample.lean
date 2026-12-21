/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerDefs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# A sharp cyclic quarter packing

This is the radix-four case of Polak and Schrijver, as given in S. C. Polak,
*New Methods in Coding Theory*, Theorem 9.3.3 (arXiv: 2005.02945, p. 117).
The proof below tracks the first digits of the base-four expansion via integer division.
The assertion concerns separation alone, with no conclusion about Hessian definiteness.
-/

@[expose] public section

namespace Twist.RootGap
open Lower

private theorem digit_step {n a : ℕ} (hn : 0 < n)
    (ha : 4 * (a % n) < n ∨ 3 * n ≤ 4 * (a % n)) (h : 3 ∣ a / n) :
    3 ∣ (a * 4) / n := by
  obtain ⟨k, hk⟩ := h
  have he := Nat.div_add_mod a n
  rw [hk] at he
  have hr := Nat.mod_lt a hn
  rcases ha with hu|hl
  · refine ⟨k * 4, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> linarith only [he, hu, Nat.zero_le (a % n)]
  · refine ⟨k * 4 + 1, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> linarith only [he, hl, hr]

private theorem digit_contradiction {n d a : ℕ}
    (hn : 3 * n = 2 * 4 ^ d + 1) (ha : 0 < a) (hu : a < n) (h : 3 ∣ (a * 4 ^ d) / n) :
    False := by
  obtain ⟨k, hk⟩ := h
  have he := Nat.div_add_mod (a * 4 ^ d) n
  rw [hk] at he
  have hp := Nat.mod_lt (a * 4 ^ d) (ha.trans hu)
  have ht := congrArg (fun v : ℕ => a * v) hn
  rcases le_or_gt a (2 * k) with hle|hgt
  · have hx := Nat.mul_le_mul_right n hle
    linarith only [he, ht, hx, ha, Nat.zero_le ((a * 4 ^ d) % n)]
  · have hx := Nat.mul_le_mul_right n (show 2 * k + 1 ≤ a by omega)
    linarith only [he, ht, hx, hp, hu]

/-- Polak's extremal orbit has strictly more than quarter-turn separation. -/
theorem packing_example {n d : ℕ} [NeZero n] (_hd : 1 ≤ d)
    (hn : 3 * n = 2 * 4 ^ d + 1) (p : ZMod n) (hp : p ≠ 0) :
    ∃ i : ℕ, i < d ∧ 1 / 4 < rho (p * 4 ^ i) := by
  by_contra hf
  have hn' : 0 < n := by omega
  have hr : (0 : ℝ) < n := by exact_mod_cast hn'
  have ha : 0 < p.val := by
    apply Nat.pos_of_ne_zero
    intro he
    apply hp
    rw [← ZMod.natCast_zmod_val p, he, Nat.cast_zero]
  have hstep (i : ℕ) (hi : i < d) :
      4 * ((p.val * 4 ^ i) % n) < n ∨ 3 * n ≤ 4 * ((p.val * 4 ^ i) % n) := by
    have h : rho (p * 4 ^ i) ≤ 1 / 4 := le_of_not_gt (fun e => hf ⟨i, hi, e⟩)
    have hv : (p * 4 ^ i).val = (p.val * 4 ^ i) % n := by
      rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
      norm_num
    have hm : 4 * min ((p * 4 ^ i).val) (n - (p * 4 ^ i).val) ≤ n := by
      unfold rho at h
      rw [div_le_div_iff₀ hr (by norm_num)] at h
      exact_mod_cast (show (4 : ℝ) * ((min ((p * 4 ^ i).val) (n - (p * 4 ^ i).val): ℕ): ℝ)
        ≤ n by linarith)
    rw [hv] at hm
    omega
  have hdiv : ∀ j, j ≤ d → 3 ∣ (p.val * 4 ^ j) / n := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [Nat.div_eq_of_lt (ZMod.val_lt p)]
    | succ i ih =>
      intro hi
      rw [pow_succ, ← mul_assoc]
      exact digit_step hn' (hstep i hi) (ih (by omega))
  exact digit_contradiction hn ha (ZMod.val_lt p) (hdiv d le_rfl)

end Twist.RootGap
