/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.OneProbe

/-!
# Expansions of fixed width

Unique expansion at fixed legal width and the first-cut rule.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {s r a : ℕ} {u v : List Bool}

theorem encoding (h : legal d a u = true) (g : legal d a v = true)
    (len : u.length = v.length) (eq : value d u = value d v) : u = v := by
  induction u generalizing a v with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      have n : u.length = v.length := by simpa using len
      have next (i : ℕ) (w : List Bool) (e : legal d i (true :: w) = true) :
          legal d (i + 1) w = true := by
        rw [legal] at e
        split at e
        · assumption
        · contradiction
      cases b <;> cases c
      · have tail : value d u = value d v := by simpa [value] using eq
        exact congrArg (false :: ·) (ih (a := 0) h g n tail)
      · have t := in_block u 0 h
        have large : value d u = (block d v.length 0).length + value d v := by
          simpa [value, weight] using eq
        rw [n] at t
        omega
      · have := in_block v 0 g
        have large : (block d v.length 0).length + value d u = value d v := by
          simpa [value, weight, n] using eq
        omega
      · have tail : value d u = value d v := by simpa [value, n] using eq
        exact congrArg (true :: ·) (ih (next _ _ h) (next _ _ g) n tail)

/-- A safe suffix for which the shifted value is exactly the cut. -/
def Primary (d s : ℕ) (u : List Bool) := safeProbe d u ∧ value d u + s = cut d u.length

theorem Primary.lower (p : Primary d s u) (i : ℕ) (h : i < u.length) : cut d i < s := by
  obtain ⟨safe, e⟩ := p
  cases u with
  | nil => simp at h
  | cons b w =>
    have le : cut d i ≤ cut d w.length := cut_mono (Nat.le_of_lt_succ h)
    cases b with
    | true =>
      have f := safe d
      rw [legal, ite_eq_right (by omega)] at f
      contradiction
    | false =>
      have t : value d w < weight d w.length := in_block w 0 (safe 0)
      simp [value, cut] at e
      omega

theorem Primary.upper (p : Primary d s u) : s ≤ cut d u.length := by
  have := p.2
  omega

theorem Primary.before {l : ℕ} (p : Primary d s u) : u.length ≤ l ↔ s ≤ cut d l := by
  refine ⟨fun h => Nat.le_trans p.upper (cut_mono h), ?_⟩
  intro h
  by_contra! f
  exact Nat.not_lt.mpr h (p.lower l f)

theorem Primary.only (p : Primary d s u) (q : Primary d s v) : u = v := by
  have e := le_antisymm (p.before.mpr q.upper) (q.before.mpr p.upper)
  exact encoding (p.1 0) (q.1 0) e (Nat.add_right_cancel
    (p.2.trans ((congrArg (cut d) e).trans q.2.symm)))

theorem cut_initial (h : r ≤ d) : cut d r + 1 = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : weight d r = 2 ^ r := by
      unfold weight
      rw [← rev_len, uncut (by omega), tile_size]
    rw [cut, e, Nat.pow_succ]
    have := ih (by omega)
    omega

theorem longer (hd : 2 ≤ d) (p : Primary d s u) :
    d - 1 ≤ u.length ↔ 2 ^ (d - 2) ≤ s := by
  have e := cut_initial (show d - 2 ≤ d by omega)
  have q := p.before (l := d - 2)
  omega

theorem large_weight (hd : 2 ≤ d) (h : d - 1 ≤ r) : 2 ^ (d - 2) ≤ weight d r := by
  have n := (prefix_depth hd (show d - 2 ≤ r by omega)).length_le
  rw [← rev_len, uncut (show 0 + (d - 2) < d by omega), tile_size] at n
  exact n

end Multinacci.Probes
