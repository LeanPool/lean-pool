/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal
public import Mathlib.Data.Set.Finite.Range

/-!
# Finite literal occurrence families

Two bounded natural coordinates enumerate every literal decomposition of a
fixed word. Long aligned rank-period witnesses are unique at each position,
so adjoining the period still gives a finite family. No cost is defined here.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The literal contexts and subword are recovered from their start and length. -/
theorem literal_decomposition_eq_take_drop {α : Type*} (w L u R : List α)
    (h : w = L ++ u ++ R) :
    (w.take L.length, (w.drop L.length).take u.length, w.drop (L.length + u.length)) =
      (L, u, R) := by
  simp only [h, List.append_assoc, List.take_left, ← List.drop_drop, List.drop_left]

/-- All literal decompositions are explicitly enumerated by two finite natural
coordinates. Excess counts merely repeat a shorter suffix; no finiteness of
the alphabet is required. -/
theorem literal_decompositions_eq_finite_range {α : Type*} (w : List α) :
    {t : List α × List α × List α | w = t.1 ++ t.2.1 ++ t.2.2} =
      Set.range (fun ij : Fin (w.length + 1) × Fin (w.length + 1) =>
        (w.take ij.1, (w.drop ij.1).take ij.2, w.drop (ij.1 + ij.2))) := by
  ext t
  constructor
  · intro h
    rcases t with ⟨L, u, R⟩
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen
    refine ⟨(⟨L.length, by omega⟩, ⟨u.length, by omega⟩), ?_⟩
    exact literal_decomposition_eq_take_drop w L u R h
  · rintro ⟨⟨i, j⟩, rfl⟩
    change w = w.take i ++ (w.drop i).take j ++ w.drop (i + j)
    rw [← List.drop_drop (i := (j : ℕ)) (j := (i : ℕ)), List.append_assoc,
      List.take_append_drop, List.take_append_drop]

/-- A fixed word has only finitely many literal subword occurrences, including
empty occurrences and occurrences touching either endpoint. -/
theorem finite_literal_decompositions {α : Type*} (w : List α) :
    Set.Finite {t : List α × List α × List α | w = t.1 ++ t.2.1 ++ t.2.2} := by
  rw [literal_decompositions_eq_finite_range]
  exact Set.finite_range _

/-- The maximal rank occurrences form a finite subset of the literal positions.
Thresholding this set does not require a separate finiteness argument. -/
theorem finite_maximalRankOccurrences {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m)) :
    Set.Finite {t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) |
      IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2} := by
  apply (finite_literal_decompositions A.toWord).subset
  intro t ht
  exact ((isMaximalRankOccurrence_iff n r A t.1 t.2.1 t.2.2).mp ht).2.1

/-- Maximal occurrences with the same starting position coincide. This gives
an unambiguous left-to-right order even before imposing a longness threshold. -/
theorem maximalRankOccurrence_start_injOn {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m)) :
    Set.InjOn
      (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) => t.1.length)
      {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2} := by
  intro x hx y hy hstart
  dsimp only at hstart
  by_cases hlength : y.2.1.length ≤ x.2.1.length
  · have h := hx.eq_of_interval_containment A x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 hy
      (by omega) (by omega)
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · have h := hy.eq_of_interval_containment A y.1 y.2.1 y.2.2 x.1 x.2.1 x.2.2 hx
      (by omega) (by omega)
    exact (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).symm

/-- Adjoining the aligned period to a long literal occurrence preserves
finiteness: projection to the position is injective by same-rank period
uniqueness. Repetition counts remain existential witnesses, not summation keys. -/
theorem finite_long_rank_period_occurrences {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (A : FreeGroup (Fin m)) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      A.toWord = p.1.1 ++ p.1.2.1 ++ p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
        ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          16 * p.2.toWord.length ≤ p.1.2.1.length} := by
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply (finite_literal_decompositions A.toWord).subset
    intro t ht
    obtain ⟨p, hp, rfl⟩ := ht
    exact hp.1
  · intro x hx y hy hxy
    rcases x with ⟨t, a⟩
    rcases y with ⟨v, b⟩
    dsimp only at hxy
    subst v
    obtain ⟨_, ha, K, hua, hlong⟩ := hx
    obtain ⟨_, hb, M, hub, _⟩ := hy
    have hab := eq_of_aligned_rank_periods_long n r hn hr a b ha hb t.2.1 K M hua hub hlong
    exact Prod.ext rfl hab

/-- In particular, the maximal long occurrences with their aligned periods
form a finite family suitable for a later finite sum of actual measures. -/
theorem finite_maximal_long_rank_period_occurrences {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (A : FreeGroup (Fin m)) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
        ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          16 * p.2.toWord.length ≤ p.1.2.1.length} := by
  apply (finite_long_rank_period_occurrences n r hn hr A).subset
  intro p hp
  exact ⟨((isMaximalRankOccurrence_iff n r A p.1.1 p.1.2.1 p.1.2.2).mp hp.1).2.1, hp.2⟩

/-- Every threshold at least sixteen, in particular the greedy cost threshold
seventy-eight, selects a finite family of maximal occurrences with aligned
periods and actual fractional-measure witnesses. This does not define a cost. -/
theorem finite_maximal_rank_occurrences_at_least {m : ℕ} (n r : ℕ)
    (hn : 16 ≤ n) (hr : 0 < r) (A : FreeGroup (Fin m)) (q : ℚ) (hq : 16 ≤ q) :
    Set.Finite {p :
      (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
        FreeGroup (Fin m) |
      IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧ p.2 ^ n ∈ relators n r ∧
        ∃ K : ℕ, p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
          q * (p.2.toWord.length : ℚ) ≤ (p.1.2.1.length : ℚ)} := by
  apply (finite_maximal_long_rank_period_occurrences n r hn hr A).subset
  intro p hp
  obtain ⟨hmax, hrel, K, hprefix, hmeasure⟩ := hp
  refine ⟨hmax, hrel, K, hprefix, ?_⟩
  have h16 : (16 : ℚ) * (p.2.toWord.length : ℚ) ≤ (p.1.2.1.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans hmeasure
  exact_mod_cast h16

end BurnsideX.Proof
