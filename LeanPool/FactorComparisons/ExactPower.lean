/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Radices
public import LeanPool.FactorComparisons.Edges2
public import LeanPool.FactorComparisons.Edges3
public import LeanPool.FactorComparisons.Edges4
public import LeanPool.FactorComparisons.Cases2
public import LeanPool.FactorComparisons.Cases3
public import LeanPool.FactorComparisons.Cases4
public import LeanPool.FactorComparisons.Cases5

/-!
# Exact comparator minima for periods that are powers of the base

Exact factor-equality state counts for all bases and exponents.
-/

public section

namespace MarkerExact
open FactorBound FactorBound.PowerTests Data Bitmap

theorem checked_count {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) :
    cost k (widths k s) [MarkerExact.initial] = positive (rowsFor k) (betaFor k) s := by
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ 5≤k by omega) with rfl|rfl|rfl|h
  · exact evaluate edges_ok_2 Cases2.regular Cases2.final Cases2.head hk hs
  · exact evaluate edges_ok_3 Cases3.regular Cases3.final Cases3.head hk hs
  · exact evaluate edges_ok_4 Cases4.regular Cases4.final Cases4.head hk hs
  · have h₁ : rowsFor k = Base5.rows := by
      unfold rowsFor
      rw [ite_eq_right (by omega : k ≠ 2), ite_eq_right (by omega : k ≠ 3),
          ite_eq_right (by omega : k ≠ 4)]
    have h₂ : betaFor k = Base5.beta := by
      unfold betaFor
      rw [ite_eq_right (by omega : k ≠ 2), ite_eq_right (by omega : k ≠ 3),
          ite_eq_right (by omega : k ≠ 4)]
    rw [h₁, h₂]
    exact common_eval h hs Cases5.regular Cases5.final Cases5.head

theorem exact_count {k s : ℕ} (hk : 2 ≤ k) :
    6 * (Nat.card (Set.range (residual k s)) : ℤ) = sixTimes k s := by
  apply card_six hk
  intro hs
  rw [range_positive hk s]
  exact checked_count hk hs

/-- Every partial comparator, with rejection on undefined steps, needs at least this many states. -/
theorem lower (k s : ℕ) (hk : 2 ≤ k) (r : ℕ)
    (start : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts start f out w ↔
      equalAt (mark (k ^ s)) (w.foldl extend FactorBound.initial)) :
    sixTimes k s ≤ 6 * (r : ℤ) := by
  have h := residual_lower hk start f out correct
  rw [← exact_count hk]
  omega

/-- A total comparator realizes the exact bound, including width zero. -/
theorem attain (k s : ℕ) (hk : 2 ≤ k) :
    ∃ (r : ℕ) (start : Fin r) (step : Fin r → Col k → Fin r) (out : Fin r → Bool),
      6 * (r : ℤ) = sixTimes k s ∧
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (mark (k ^ s)) (w.foldl extend FactorBound.initial) := by
  obtain ⟨start, step, out, h⟩ := residual_upper hk s
  exact ⟨_, start, step, out, exact_count hk, h⟩

end MarkerExact
