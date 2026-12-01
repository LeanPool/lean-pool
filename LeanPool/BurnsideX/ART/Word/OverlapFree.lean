/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Basic

/-!
# Elementary consequences of explicit overlap avoidance

The sequence-existence theorem used by the paper is proved separately using
the explicit Thue–Morse construction in `ART.Word.ThueMorseSeq`.
Here all avoidance properties are explicit hypotheses, using existing lists
and `List.HasPeriod`; no new predicate or sequence is defined.
-/

@[expose] public section

namespace ART.OverlapFree

/-- The cube of any finite word has that word's length as a period. -/
theorem hasPeriod_cube {α : Type*} (B : List α) :
    List.HasPeriod (List.replicate 3 B).flatten B.length := by
  have hcube : (List.replicate 3 B).flatten = B ++ B ++ B := by
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hcube, List.HasPeriod]
  have htake : (B ++ B ++ B).take B.length = B := by
    rw [List.append_assoc, List.take_left]
  rw [htake]
  exact ⟨B, by simp only [List.append_assoc]⟩

/-- If no length-`2k+1` factor has positive period `k`, then the word contains
no nonempty cube. The shorter forbidden factor is a prefix of any cube. -/
theorem no_cube_of_no_periodic_blocks {α : Type*} (w : List α)
    (havoid : ∀ (U : List α) (k : ℕ), U <:+: w → 0 < k →
      U.length = 2 * k + 1 → ¬List.HasPeriod U k) :
    ∀ B : List α, B ≠ [] → ¬(List.replicate 3 B).flatten <:+: w := by
  intro B hB hcube
  have hpos : 0 < B.length := List.length_pos_iff.mpr hB
  have hlen : (List.replicate 3 B).flatten.length = 3 * B.length := by
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.length_append, List.length_nil]
    omega
  have hshort : 2 * B.length + 1 ≤ (List.replicate 3 B).flatten.length := by
    rw [hlen]
    omega
  have hpref := List.take_prefix (2 * B.length + 1) (List.replicate 3 B).flatten
  have hper := (hasPeriod_cube B).infix hpref.isInfix
  apply havoid _ B.length (hpref.isInfix.trans hcube) hpos ?_ hper
  rw [List.length_take, Nat.min_eq_left hshort]

/-- The explicit index-separation property excludes a short periodic window.
It is the `BBb` avoidance required by the paper, at the minimal extra length. -/
theorem not_hasPeriod_window {α : Type*} (s : ℕ → α)
    (havoid : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j))
    (start period : ℕ) (hperiod : 0 < period) :
    ¬List.HasPeriod (List.ofFn (fun i : Fin (2 * period + 1) => s (start + i))) period := by
  intro hper
  obtain ⟨j, hj, hne⟩ := havoid start period hperiod
  have hjlen : j < (List.ofFn (fun i : Fin (2 * period + 1) => s (start + i))).length - period := by
    rw [List.length_ofFn]
    omega
  have heq := List.hasPeriod_iff_getElem?.mp hper j hjlen
  rw [List.getElem?_ofFn, List.getElem?_ofFn,
    dite_eq_left (by omega : j < 2 * period + 1),
    dite_eq_left (by omega : j + period < 2 * period + 1)] at heq
  apply hne
  simpa only [Option.some.injEq, Nat.add_assoc, Nat.add_comm j period] using heq

/-- A factor of a finite sequence prefix is a window of that sequence, with
the same length and an explicit starting index. -/
theorem eq_window_of_infix_prefix {α : Type*} (s : ℕ → α) (N : ℕ)
    (U : List α) (hU : U <:+: List.ofFn (fun i : Fin N => s i)) :
    ∃ start, U = List.ofFn (fun i : Fin U.length => s (start + i)) := by
  obtain ⟨start, hlength, hget⟩ := List.infix_iff_getElem?.mp hU
  rw [List.length_ofFn] at hlength
  refine ⟨start, List.ext_getElem (by rw [List.length_ofFn]) ?_⟩
  intro i hi _
  have heq := hget i hi
  rw [List.getElem?_ofFn, dite_eq_left (by omega : i + start < N)] at heq
  rw [List.getElem_ofFn]
  simpa only [Option.some.injEq, Nat.add_comm i start] using heq.symm

/-- Every factor of a finite prefix satisfies the sequence's explicit
prohibition on length-`2k+1` blocks of period `k`. -/
theorem no_periodic_blocks_prefix {α : Type*} (s : ℕ → α)
    (havoid : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j)) (N : ℕ) :
    ∀ (U : List α) (k : ℕ), U <:+: List.ofFn (fun i : Fin N => s i) →
      0 < k → U.length = 2 * k + 1 → ¬List.HasPeriod U k := by
  intro U k hU hk hlen
  obtain ⟨start, hwindow⟩ := eq_window_of_infix_prefix s N U hU
  have hwindow' : U = List.ofFn (fun i : Fin (2 * k + 1) => s (start + i)) := by
    simpa only [hlen, Fin.val_cast] using hwindow
  rw [hwindow']
  exact not_hasPeriod_window s havoid start k hk

/-- Every finite prefix of a sequence satisfying the explicit overlap-avoidance
input contains no nonempty cube. No sequence-existence theorem is assumed here. -/
theorem no_cube_prefix {α : Type*} (s : ℕ → α)
    (havoid : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j)) (N : ℕ) :
    ∀ B : List α, B ≠ [] →
      ¬(List.replicate 3 B).flatten <:+: List.ofFn (fun i : Fin N => s i) := by
  exact no_cube_of_no_periodic_blocks _ (no_periodic_blocks_prefix s havoid N)

end ART.OverlapFree
