/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RetainedLongCenterFullCount
import all LeanPool.BurnsideX.Proof.Semicanonical.PreparedOwnerInputCyclicMarker

/-! # Long fractions between two phase markers -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A selected marker on either side of the middle puts that middle inside
the original power. The markers need not touch either of the middle cuts. -/
theorem infix_of_phase_markers_on_both_sides {α : Type*}
    (w P power R X Q Y : List α) (phaseStart blockLength markerLength M low high : ℕ)
    (hPower : w = P ++ power ++ R) (hMiddle : w = X ++ Q ++ Y)
    (hStart : P.length ≤ phaseStart) (hEnd : phaseStart + M * blockLength ≤ P.length + power.length)
    (hLeft : 0 < ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * blockLength ∧ phaseStart + k * blockLength + markerLength ≤
          X.length)).card)
    (hRight : 0 < ((Finset.range M).filter (fun k => X.length + Q.length ≤ phaseStart + k *
        blockLength ∧
      phaseStart + k * blockLength + markerLength ≤ high)).card) : Q <:+: power := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hLeft
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hRight
  obtain ⟨_, _, hBefore⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjM, hAfter, _⟩ := Finset.mem_filter.mp hj
  have hjLe := (Finset.mem_range.mp hjM).le
  have hOffset := Nat.mul_le_mul_right blockLength hjLe
  exact isInfix_of_literal_interval_containment w X Q Y P power R hMiddle hPower (by omega)
      (by omega)

/-- A 31-period infix in the original tested power leaves a 30-period
current-rank marker in a single cyclic cut of its primitive root. The
fraction may start at any phase of its own period. Its aligned marker
retains the actual centre's period length. -/
theorem cyclic_thirty_marker_of_retained_fraction
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a) (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hb : b ^ n ∈ relators n s)
    (N J : ℕ) (z : List (Fin m × Bool)) (hz : z <:+: (List.replicate J b.toWord).flatten)
    (hLong : 31 * b.toWord.length ≤ z.length)
    (hInside : z <:+: (List.replicate N a.toWord).flatten) :
    ∃ d : FreeGroup (Fin m), d ^ n ∈ relators n s ∧ d.toWord.length = b.toWord.length ∧
      ∃ cut : ℕ, (List.replicate 30 d.toWord).flatten <:+: a.toWord.rotate cut := by
  obtain ⟨d, K, hd, hLength, hPrefix⟩ := exists_aligned_rank_period
    m n hm hn hbound s (by omega) hprev b hb z J hz
  have hWhole : (List.replicate 31 d.toWord).flatten <+: z :=
    List.prefix_of_prefix_length_le (flatten_replicate_prefix d.toWord (Nat.le_max_left 31 K))
      (hPrefix.trans (flatten_replicate_prefix _ (Nat.le_max_right 31 K)))
      (by simpa only [PowerRemainder.length_flatten_replicate, hLength] using hLong)
  exact ⟨d, hd, hLength, actual_cyclic_thirty_marker_of_thirtyone_in_original_power
    hm hn hbound hs hprev a d ha hcan hnot hd N (hWhole.isInfix.trans hInside)⟩

end BurnsideX.Proof
