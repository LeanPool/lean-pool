/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Basic

/-! # Diffusion width interface: walk evolution

The discrete walk starts at the intercept sigma
squared and adds exactly one declared increment per
step; it is strictly increasing at positive
increment, crosses every declared target in finite
steps, and its accumulation differs from the sharp
accumulation by exactly step count times sigma
squared.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known diffusion
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.DiffusionWidthInterface

public section

theorem walk_step_diff (a sigma h : Rat) (n : Nat) :
    walk a sigma h (n + 1) - walk a sigma h n = a * h := by
  rw [walk_succ]; grind

theorem walk_mono_step {a sigma h : Rat} (ha : 0 < a)
    (hh : 0 < h) (n : Nat) :
    walk a sigma h n < walk a sigma h (n + 1) := by
  have h1 : 0 < a * h := Rat.mul_pos ha hh
  rw [walk_succ]; grind

theorem walk_mono_step_le {a sigma h : Rat} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (n : Nat) :
    walk a sigma h n ≤ walk a sigma h (n + 1) := by
  have h1 : 0 ≤ a * h := Rat.mul_nonneg ha hh
  rw [walk_succ]; grind

theorem walk_ge_intercept {a sigma h : Rat} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (n : Nat) :
    sigma * sigma ≤ walk a sigma h n := by
  rw [walk_closed]
  have h1 : 0 ≤ (n : Rat) * (a * h) :=
    Rat.mul_nonneg (nat_cast_nonneg n) (Rat.mul_nonneg ha hh)
  grind

theorem walk_pos {a sigma h : Rat} (ha : 0 < a)
    (hh : 0 < h) (_hs : 0 ≤ sigma) {n : Nat} (hn : 0 < n) :
    0 < walk a sigma h n := by
  rw [walk_closed]
  have h1 : 0 < (n : Rat) := nat_cast_pos hn
  have h2 : 0 < (n : Rat) * (a * h) :=
    Rat.mul_pos h1 (Rat.mul_pos ha hh)
  have h3 : 0 ≤ sigma * sigma := sq_nonneg sigma
  grind

theorem walk_crossing {a sigma h Y : Rat} (ha : 0 < a)
    (hh : 0 < h) : ∃ n : Nat, Y < walk a sigma h n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((Y - sigma * sigma) / (a * h))
  refine ⟨n, ?_⟩
  rw [walk_closed]
  have hpos : 0 < a * h := Rat.mul_pos ha hh
  have hkey : (Y - sigma * sigma) / (a * h) * (a * h)
      < (n : Rat) * (a * h) :=
    Rat.mul_lt_mul_of_pos_right hn hpos
  rw [Rat.div_mul_cancel (by grind : a * h ≠ 0)] at hkey
  grind

theorem walk_eventually_gt {a sigma h Y : Rat} (ha : 0 < a)
    (hh : 0 < h) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → Y < walk a sigma h n := by
  obtain ⟨N, hN⟩ := walk_crossing (sigma := sigma) (Y := Y) ha hh
  refine ⟨N, fun n hn => ?_⟩
  rw [walk_closed] at hN ⊢
  have hcast : (N : Rat) ≤ n := by exact_mod_cast hn
  have h1 : (N : Rat) * (a * h) ≤ (n : Rat) * (a * h) :=
    Rat.mul_le_mul_of_nonneg_right hcast
      (Rat.mul_nonneg (by grind) (by grind))
  grind

theorem walkSum_nonneg {a sigma h : Rat} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (n : Nat) : 0 ≤ walkSum a sigma h n := by
  induction n with
  | zero => rw [walkSum_zero]; grind
  | succ k ih =>
    rw [walkSum_succ]
    have h1 : 0 ≤ walk a sigma h k := by
      have h2 := walk_ge_intercept (sigma := sigma) ha hh k
      have h3 : 0 ≤ sigma * sigma := sq_nonneg sigma
      grind
    grind

theorem walkSum_mono {a sigma h : Rat} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (n : Nat) :
    walkSum a sigma h n ≤ walkSum a sigma h (n + 1) := by
  rw [walkSum_succ]
  have h1 : 0 ≤ walk a sigma h n := by
    have h2 := walk_ge_intercept (sigma := sigma) ha hh n
    have h3 : 0 ≤ sigma * sigma := sq_nonneg sigma
    grind
  grind

theorem walk_zero_width (a h : Rat) (n : Nat) :
    walk a 0 h n = (n : Rat) * (a * h) := by
  rw [walk_closed]; grind

theorem walk_zero_step (a sigma : Rat) (n : Nat) :
    walk a sigma 0 n = sigma * sigma := by
  rw [walk_closed]; grind

theorem walk_eq_msd {a sigma h : Rat} (n : Nat) :
    walk a sigma h n = msd a sigma ((n : Rat) * h) := by
  rw [walk_closed]
  unfold msd; grind


theorem walkSum_sharp_closed (a h : Rat) (n : Nat) :
    2 * walkSum a 0 h n
      = a * h * (n : Rat) * ((n : Rat) - 1) := by
  have h1 := walkSum_closed a 0 h n
  grind

theorem walk_add_steps (a sigma h : Rat) (m n : Nat) :
    walk a sigma h (m + n)
      = walk a sigma h m + (n : Rat) * (a * h) := by
  rw [walk_closed, walk_closed]
  have hcast : (((m + n : Nat)) : Rat) = (m : Rat) + n := by
    simp
  rw [hcast]; grind

/-- Main: evolution_closed_form. -/
theorem evolution_closed_form {a sigma h Y : Rat} (ha : 0 < a) (hh : 0 < h) (_hs : 0 ≤ sigma) :
    (∀ n : Nat, walk a sigma h n = sigma * sigma + (n : Rat) * (a * h)) ∧
      (∀ n : Nat, walk a sigma h n < walk a sigma h (n + 1)) ∧
      (∀ n : Nat, sigma * sigma ≤ walk a sigma h n) ∧
      (∃ n : Nat, Y < walk a sigma h n) ∧
      (∃ N : Nat, ∀ n : Nat, N ≤ n → Y < walk a sigma h n) ∧
      (∀ n : Nat, walk a sigma h n = msd a sigma ((n : Rat) * h)) := by
  exact ⟨fun n => walk_closed a sigma h n,
    fun n => walk_mono_step ha hh n,
    fun n => walk_ge_intercept (by grind) (by grind) n,
    walk_crossing ha hh,
    walk_eventually_gt ha hh,
    fun n => walk_eq_msd n⟩

/-- Main: deviation_accumulation. -/
theorem deviation_accumulation {a sigma h : Rat} (ha : 0 < a) (hh : 0 < h) (hs : 0 < sigma) :
    (∀ n : Nat, walkSum a sigma h n - walkSum a 0 h n = (n : Rat) * (sigma * sigma)) ∧
      (∀ n : Nat, 0 ≤ walkSum a sigma h n) ∧
      (∀ n : Nat, walkSum a sigma h n ≤ walkSum a sigma h (n + 1)) ∧
      (∀ n : Nat, 0 < n → walkSum a 0 h n < walkSum a sigma h n) ∧
      walkSum a sigma h 0 = 0 := by
  exact ⟨fun n => walkSum_excess a sigma h n,
    fun n => walkSum_nonneg (by grind) (by grind) n,
    fun n => walkSum_mono (by grind) (by grind) n,
    fun n hn => by have h1 := walkSum_excess a sigma h n; have h2 : 0 < (n : Rat) * (sigma * sigma)
      := Rat.mul_pos (nat_cast_pos hn) (sq_pos_of_pos hs); grind,
    walkSum_zero a sigma h⟩

end

end DiffusionWidthInterface

end LeanPool
