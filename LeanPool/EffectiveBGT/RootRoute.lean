/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootSpeeds

/-! Mixed words with separate length budgets for the two alphabets.
All prefixes remain in the part of the orbit covered by the net. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap
open scoped Pointwise

variable {G : Type} [Group G] {H T : Finset G} {x y : G} {i j m n k u : ℕ}

/-- A word route that records active and base step counts separately. -/
inductive Route (H T : Finset G) : ℕ → ℕ → G → Prop
  | start : Route H T 0 0 1
  | act {i j : ℕ} {x s : G} : Route H T i j x → s ∈ H → Route H T (i + 1) j (x * s)
  | base {i j : ℕ} {x t : G} : Route H T i j x → t ∈ T → Route H T i (j + 1) (x * t)
  | pad {i j m n : ℕ} {x : G} : Route H T i j x → i ≤ m → j ≤ n → Route H T m n x

namespace Route

theorem one (H T : Finset G) (m n : ℕ) : Route H T m n 1 :=
  start.pad (Nat.zero_le _) (Nat.zero_le _)

theorem active (hx : x ∈ H) : Route H T 1 0 x := by
  simpa using act (start (T := T)) hx

theorem ambient (hx : x ∈ T) : Route H T 0 1 x := by
  simpa using base (start (H := H)) hx

theorem mul (hx : Route H T i j x) (hy : Route H T m n y) :
    Route H T (i + m) (j + n) (x * y) := by
  induction hy with
  | start => simpa
  | act _ h ih => rw [← mul_assoc, ← Nat.add_assoc]; exact ih.act h
  | base _ h ih => rw [← mul_assoc, ← Nat.add_assoc]; exact ih.base h
  | pad _ a b ih => exact ih.pad (Nat.add_le_add_left a _) (Nat.add_le_add_left b _)

theorem inv (h : Alphabet H) (t : Alphabet T) (hx : Route H T i j x) :
    Route H T i j x⁻¹ := by
  induction hx with
  | start => rw [inv_one]; exact start
  | @act i j x s _ hs ih =>
    rw [_root_.mul_inv_rev]
    simpa only [zero_add, Nat.add_comm 1] using (active (h.inv s hs)).mul ih
  | @base i j x s _ hs ih =>
    rw [_root_.mul_inv_rev]
    simpa only [zero_add, Nat.add_comm 1] using (ambient (t.inv s hs)).mul ih
  | pad _ a b ih => exact ih.pad a b

variable [DecidableEq G] {S : Finset G}

theorem power (r : ∀ s ∈ S, Route H T i j s) (hx : x ∈ S ^ k) :
    Route H T (i * k) (j * k) x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    rw [hx]; exact one _ _ _ _
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (ih hy).mul (r _ hz)

theorem active_power (hx : x ∈ H ^ k) : Route H T k 0 x := by
  simpa using power (T := T) (fun _ hs => active hs) hx

theorem ambient_power (hx : x ∈ T ^ k) : Route H T 0 k x := by
  simpa using power (H := H) (fun _ hs => ambient hs) hx

end Route

namespace Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {H T : Finset (Perm ι)}
    {s : Perm ι} (F : Smooth v H T u)

theorem price (p : Route H T i j s) :
    (speed u u : ℝ) * len (jump F.vec s) ≤ (i : ℝ) + (2 : ℝ) ^ u * j := by
  induction p with
  | start => simp
  | @act i j x s _ hs ih =>
    have e := mul_le_mul_of_nonneg_left (jump_triangle F.vec x s) (Nat.cast_nonneg (speed u u))
    rw [Nat.cast_succ]
    linarith only [e, ih, F.act _ hs]
  | @base i j x t _ ht ih =>
    have e := mul_le_mul_of_nonneg_left (jump_triangle F.vec x t) (Nat.cast_nonneg (speed u u))
    have w : (speed u u : ℝ) * len (jump F.vec t) ≤ (2 : ℝ) ^ u := by
      rw [speed, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((u : ℝ) ^
          1700),
        mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (F.base _ ht)
    rw [Nat.cast_succ]
    linarith only [e, ih, w]
  | pad _ a b ih => exact ih.trans (by gcongr)

include F

theorem close_route (h : Size u) (p : Route H T i j s) (a : i ≤ 2 ^ u) (b : j ≤ u ^ 100) :
    len (jump v s) ≤ 1 / 3 := by
  have up := h.up
  have small : (u : ℝ) ^ 1700 * len (jump F.vec s) ≤ 1 + (u : ℝ) ^ 100 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ u by positivity)
    have z := F.price p
    rw [speed, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at z
    linarith only [z, show (i : ℝ) ≤ 2 ^ u by exact_mod_cast a,
      mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ (u : ℝ) ^ 100 by exact_mod_cast b)
        (show (0 : ℝ) ≤ 2 ^ u by positivity)]
  have l : len (jump F.vec s) ≤ 1 / 10 := by
    apply le_of_mul_le_mul_left _ (pow_pos up 1700)
    linarith only [small, h.grow (by decide : 100 < 1700),
      one_le_pow₀ (n := 100) h.one]
  have q := h.tiny (by decide : 0 < 5)
  rw [pow_zero] at q
  linarith only [l, change_vector F.vec v s, F.close, q]

theorem path (h : Size u) (p : Route H T i j s) (a : i ≤ 2 ^ u) (b : j ≤ u ^ 100) :
    Reach v H T s := by
  induction p with
  | start => exact .start
  | act p hs ih => exact .next (ih (by omega) b) (.inl hs) (F.close_route h (.act p hs) a b)
  | base p ht ih => exact .next (ih a (by omega)) (.inr ht) (F.close_route h (.base p ht) a b)
  | pad _ ai bj ih => exact ih (ai.trans a) (bj.trans b)

end Smooth
end BGT.Root
