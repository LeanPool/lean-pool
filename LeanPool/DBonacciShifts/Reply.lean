/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Far

/-!
# Reading the second offset

Read the second test at its first admissible height. The top letter uses its forced
successor.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {t a b : ℕ} {z : List ℕ}

/-- Letter response at the second offset, with d equal to t + 2. -/
def reply (t a : ℕ) := if a = t + 1 then t + 1 else if a = 0 then t else a - 1

theorem reply_inj (ha : a < t + 2) (hb : b < t + 2) (h : reply t a = reply t b) :
    a = b := by
  unfold reply at h
  split_ifs at h <;> omega

theorem fixed (h : Occ (t + 2) z [a, b]) (ha : a < t + 2) (adj : a = 0 ∨ b = 0) :
    sample (t + 2) (t + 1) (cut (t + 2) (t + 1) + 2 ^ t) z = some (reply t a) := by
  have hd : 2 ≤ t + 2 := by omega
  have addr : revMap (t + 2) (t + 1) [a, b] =
      revBlock (t + 2) (t + 1) a ++ revBlock (t + 2) (t + 1) b := by simp [revMap]
  have pos := Nat.two_pow_pos t
  by_cases e : a = t + 1
  · subst a
    obtain rfl : b = 0 := by omega
    rw [top, uncut (by omega), uncut (by omega), Nat.zero_add, Nat.zero_add] at addr
    rw [beyond hd h _ _ (by rw [addr, List.length_append, tile_size, tile_size]; omega),
        addr, List.getElem?_append_right (by rw [tile_size]), tile_size, Nat.sub_self]
    simp [reply, tile]
  have reset0 : revBlock (t + 2) t 0 = tile t t := by rw [uncut (by omega), Nat.zero_add]
  rw [revBlock.eq_2 (t + 2) a t, ite_eq_left (by omega), reset0] at addr
  by_cases f : a = 0
  · subst a
    rw [uncut (by omega)] at addr
    rw [beyond hd h _ _ (by rw [addr, List.length_append, List.length_append, tile_size, tile_size]
                            omega), addr, List.getElem?_append_left
          (by rw [List.length_append, tile_size, tile_size]; omega),
        List.getElem?_append_right (by rw [tile_size]), tile_size, Nat.sub_self]
    simp [reply, tile]
  · have i : a - 1 < t := by omega
    have n := shrink (show a + 1 < t + 2 by omega) (show t ≤ t + 2 by omega) (by omega)
    rw [show a + 1 + t - (t + 2) = a - 1 by omega] at n
    have pos' := Nat.two_pow_pos (a - 1)
    have less : 2 ^ (a - 1) < 2 ^ t := Nat.pow_lt_pow_right (by decide) i
    rw [beyond hd h _ _ (by rw [addr, List.length_append, List.length_append, tile_size]; omega),
        addr, List.getElem?_append_left (by rw [List.length_append, tile_size]; omega),
        List.getElem?_append_right (by omega),
        show 2 ^ t - (revBlock (t + 2) t (a + 1)).length = 2 ^ (a - 1) by omega,
        tile_power t i]
    simp [reply, e, f]

theorem second (t : ℕ) :
    Separates (t + 2) (t + 1) (cut (t + 2) (t + 1) + 2 ^ t) := by
  intro z w a b ha hb eq
  have hd : 2 ≤ t + 2 := by omega
  obtain ⟨p, _, hp, rfl, H, A, _⟩ := realizable hd ha
  obtain ⟨q, _, hq, rfl, K, B, _⟩ := realizable hd hb
  have x := last_lt (by omega) p hp
  have y := last_lt (by omega) q hq
  rw [fixed H x A, fixed K y B] at eq
  exact reply_inj x y (Option.some.inj eq)

theorem origin (d r a : ℕ) :
    ∃ w, revBlock d r a = turn d r a :: w := by
  induction r generalizing a with
  | zero => exact ⟨[], rfl⟩
  | succ r ih =>
    rw [revBlock, turn, rotate]
    split
    · obtain ⟨w, h⟩ := ih (a + 1)
      rw [h]
      exact ⟨_, rfl⟩
    · rw [List.nil_append]
      exact ih 0

theorem start_read (hd : 2 ≤ d) (r : ℕ) (h : Occ d z [a]) :
    sample d r (cut d r + 0) z = some (turn d r a) := by
  obtain ⟨w, e⟩ := origin d r a
  rw [beyond hd h _ _ (by simp [revMap, e])]
  simp [revMap, e]

theorem criterion (hd : 2 ≤ d) (r j : ℕ) : Separates d r j ↔ Hit d r j := by
  refine ⟨fun s => necessity hd s, ?_⟩
  rintro (rfl | ⟨h, rfl⟩)
  · intro z w x y a b e
    have i := (lift_point hd a).2
    have l := (lift_point hd b).2
    exact turn_inj r x y i l (Option.some.inj
      ((start_read hd r a).symm.trans (e.trans (start_read hd r b))))
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 2 := ⟨d - 2, by omega⟩
    exact @Separates.higher _ _ _ hd (second t) _ h

end Multinacci.Probes
