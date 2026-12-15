/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicCapGuard

/-! # A periodic guard at a prescribed raw offset with separate reserves -/

@[expose] public section

namespace ART

/-- A prescribed periodic interval stays inside any retained middle with
short end caps. The two explicit budgets give separate strict reserves,
while the same raw prefix and suffix cuts are retained. -/
theorem exists_offset_periodic_guard_between_short_caps {α : Type*}
    (c V D middle E : List α) (K offset count leftReserve rightReserve : ℕ)
    (hperiod : V <+: (List.replicate K c).flatten)
    (hlong : (offset + count + 15 + rightReserve) * c.length ≤ V.length)
    (hoffset : 15 + leftReserve ≤ offset)
    (hraw : V = D ++ middle ++ E)
    (hD : D.length < 15 * c.length) (hE : E.length < 15 * c.length) :
    ∃ x y Q : List α,
      V = (List.replicate offset c).flatten ++ (List.replicate count c).flatten ++ Q ∧
      middle = x ++ (List.replicate count c).flatten ++ y ∧
      (List.replicate offset c).flatten = D ++ x ∧ Q = y ++ E ∧
      leftReserve * c.length < x.length ∧ rightReserve * c.length < y.length := by
  have hlong' := hlong
  simp only [Nat.add_mul] at hlong'
  have hoffset' := Nat.mul_le_mul_right c.length hoffset
  rw [Nat.add_mul] at hoffset'
  have hprefix : (List.replicate (offset + count) c).flatten <+: V := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix c (show offset + count ≤ offset + count + K by omega))
      (hperiod.trans (flatten_replicate_prefix c (show K ≤ offset + count + K by omega)))
    rw [PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  obtain ⟨Q, hQ⟩ := hprefix
  have hsplit : (List.replicate (offset + count) c).flatten =
      (List.replicate offset c).flatten ++ (List.replicate count c).flatten := by
    rw [List.replicate_add, List.flatten_append]
  have hword : V = (List.replicate offset c).flatten ++
      (List.replicate count c).flatten ++ Q := by rw [← hQ, hsplit]
  have hrawlen := congrArg List.length hraw
  simp only [List.length_append] at hrawlen
  obtain ⟨x, y, hx, hy, hmiddle⟩ := exists_pieces_of_literal_interval_containment
    V (List.replicate offset c).flatten (List.replicate count c).flatten Q D middle E
      hword hraw (by rw [PowerRemainder.length_flatten_replicate]; omega) (by
        simp only [PowerRemainder.length_flatten_replicate]
        omega)
  have hxlen := congrArg List.length hx
  have hylen := congrArg List.length hy
  have hwordlen := congrArg List.length hword
  simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    at hxlen hylen hwordlen
  exact ⟨x, y, Q, hword, hmiddle, hx, hy, by omega, by omega⟩

/-- Choose a fixed original guard at any whole-period source offset, while
retaining the actual prefix and an explicit remaining reserve. This covers
the asymmetric original-neighbour guards[15,31] and[47,63] in an eligible
seventy-eight-period body. -/
theorem exists_original_periodic_guard_at_offset {α : Type*}
    (c u : List α) (K offset count reserve : ℕ)
    (hperiod : u <+: (List.replicate K c).flatten)
    (hlong : (offset + count + reserve) * c.length ≤ u.length) :
    ∃ Q : List α, u = (List.replicate offset c).flatten ++
      (List.replicate count c).flatten ++ Q ∧ reserve * c.length ≤ Q.length := by
  have hlong' := hlong
  simp only [Nat.add_mul] at hlong'
  have hprefix : (List.replicate (offset + count) c).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix c (show offset + count ≤ offset + count + K by omega))
      (hperiod.trans (flatten_replicate_prefix c (show K ≤ offset + count + K by omega)))
    rw [PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  obtain ⟨Q, hQ⟩ := hprefix
  have hword : u = (List.replicate offset c).flatten ++
      (List.replicate count c).flatten ++ Q := by
    rw [← hQ, List.replicate_add, List.flatten_append]
  have hlen := congrArg List.length hword
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
  exact ⟨Q, hword, by omega⟩
end ART
