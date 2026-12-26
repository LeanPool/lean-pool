/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.ProbeLift

/-!
# Binary ruler sequences in short blocks

Short blocks follow the binary ruler function. A reset removes a power of two.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

/-- The finite binary ruler sequence, built by inserting a central letter. -/
def core : ℕ → List ℕ
  | 0 => []
  | r + 1 => core r ++ r :: core r

/-- Place a letter before the ruler sequence. -/
def tile (r x : ℕ) := x :: core r

variable {r x i : ℕ}

theorem tile_split (r x : ℕ) : tile (r + 1) x = tile r x ++ tile r r := rfl

theorem core_size (r : ℕ) : (core r).length + 1 = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [core, List.length_append, List.length_cons, Nat.pow_succ]
    omega

theorem tile_size (r x : ℕ) : (tile r x).length = 2 ^ r := core_size r

theorem tile_power (x : ℕ) (h : i < r) : (tile r x)[2 ^ i]? = some i := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [tile_split]
    by_cases h' : i < r
    · rw [List.getElem?_append_left
        (by rw [tile_size]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) h'), ih x h']
    · obtain rfl : i = r := by omega
      rw [List.getElem?_append_right (by rw [tile_size]), tile_size, Nat.sub_self]
      rfl

theorem uncut (h : x + r < d) : revBlock d r x = tile r (x + r) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [revBlock, ite_eq_left_iff.mpr (by intro no; omega), ih (by omega), ih (by omega),
      tile_split, Nat.zero_add, show x + 1 + r = x + (r + 1) by omega]

theorem reset (hx : x < d) (h : x + r = d) : revBlock d r x = core r := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [revBlock, uncut (show 0 + r < d by omega), Nat.zero_add, core]
    by_cases e : x + 1 < d
    · rw [ite_eq_left e, ih e (by omega)]
      rfl
    · have : r = 0 := by omega
      subst r
      simp [e, tile, core]

theorem shrink (hx : x < d) (hr : r ≤ d) (h : d ≤ x + r) :
    (revBlock d r x).length + 2 ^ (x + r - d) = 2 ^ r := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [revBlock, List.length_append, uncut (show 0 + r < d by omega), tile_size, Nat.pow_succ]
    by_cases e : x + 1 < d
    · rw [ite_eq_left e, show x + (r + 1) - d = x + 1 + r - d by omega]
      have := ih e (by omega) (by omega)
      omega
    · rw [ite_eq_right e, List.length_nil, show x + (r + 1) - d = r by omega]
      omega

end Multinacci.Probes
