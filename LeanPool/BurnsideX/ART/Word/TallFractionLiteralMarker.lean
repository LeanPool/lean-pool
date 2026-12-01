/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicWindows
public import LeanPool.BurnsideX.ART.Word.PowerBlockBounds

/-! # A long short fraction supplies a marker in the fixed period itself -/

@[expose] public section

namespace ART

/-- A fraction fitting in three copies of one period cannot avoid its
requested whole marker in every copy: each copy would contribute at most
one marker length plus one further period. The marker is in the literal
fixed period, so no cyclic phase needs to be silently chosen. -/
theorem replicate_infix_period_of_long_short_fraction {α : Type*}
    (a b u : List α) (N K count : ℕ)
    (hu : u <:+: (List.replicate N a).flatten)
    (hFraction : u <:+: (List.replicate K b).flatten)
    (hShort : u.length ≤ 2 * a.length)
    (hLong : 3 * ((count + 1) * b.length) < u.length) :
    (List.replicate count b).flatten <:+: a := by
  by_contra hMissing
  have hThree := infix_three_copies_of_length_le_two a u N hu hShort
  have hCapacity (B : List α) (hB : B ∈ List.replicate 3 a) (v : List α)
      (hv : v <:+: (List.replicate K b).flatten) (hInside : v <:+: B) :
      v.length ≤ (count + 1) * b.length := by
    have hBa : B = a := (List.mem_replicate.mp hB).2
    by_contra hTooLong
    apply hMissing
    exact (replicate_infix_of_long_factor b count K v hv (by omega)).trans
      (by simpa only [hBa] using hInside)
  have hBound := shared_infix_length_le_sum_block_capacities
    (List.replicate K b).flatten (List.replicate 3 a) (fun _ => (count + 1) * b.length)
      hCapacity u hFraction hThree
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hBound
  omega

/-- The complete-family 78-period threshold supplies a literal fifteenth
power in the ambient period whenever the actual marked fraction is shorter
than two ambient periods. -/
theorem fifteen_power_infix_period_of_seventy_eight_fraction {α : Type*}
    (a b u : List α) (N K : ℕ) (hb : 0 < b.length)
    (hu : u <:+: (List.replicate N a).flatten)
    (hFraction : u <:+: (List.replicate K b).flatten)
    (hShort : u.length < 2 * a.length) (hLong : 78 * b.length ≤ u.length) :
    (List.replicate 15 b).flatten <:+: a := by
  exact replicate_infix_period_of_long_short_fraction a b u N K 15
    hu hFraction hShort.le (by omega)

end ART
