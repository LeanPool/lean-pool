/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Pulses

/-!
# Testing a candidate offset after two successful alignments

With two successful shifts, the ends test the entire interior.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- Two distinct signed offsets both give a match. -/
def twoHits (Q : Int) (N : Nat) (X Y : Int → α) : Prop :=
  ∃ d e : Int, aligned Q N X Y d ∧ aligned Q N X Y e ∧ d < e

theorem double_period {Q : Int} {N : Nat} {X Y : Int → α}
    (size : 4 * Q ≤ start Q N) (hits : twoHits Q N X Y) :
    ∃ (d p : Int) (g : Int → α), aligned Q N X Y d ∧ 0 < p ∧ p < 2 * Q ∧
      repeats g p ∧ ∀ t, 0 ≤ t → t < start Q N → g t = X t := by
  obtain ⟨d, e, hd, he, lt⟩ := hits
  obtain ⟨l, r, x⟩ := hd
  obtain ⟨v, w, y⟩ := he
  let p := e - d
  have small : 0 < p ∧ p < 2 * Q := by unfold p; omega
  have part : segment X p (start Q N - p - p) p := by
    intro j jl ju
    rw [x _ (by omega) (by omega), y j (by omega) (by omega)]
    congr 1
    unfold p
    omega
  obtain ⟨g, gp, agree⟩ := extend small.1 (by omega) part
  exact ⟨d, p, g, ⟨l, r, x⟩, small.1, small.2, gp, fun t l r => agree t (by omega) (by omega)⟩

theorem end_test (Q : Int) (N : Nat) (X Y : Int → α) (r : Int)
    (size : 4 * Q ≤ start Q N) (hits : twoHits Q N X Y)
    (rl : -Q < r) (ru : r < Q)
    (ends : ∀ j, 0 ≤ j → j < start Q N → j < 4 * Q ∨ start Q N - 4 * Q ≤ j →
      X j = Y (Q + r + j)) : aligned Q N X Y r := by
  obtain ⟨d, p, g, ⟨dl, dr, h⟩, pl, pr, gp, agree⟩ := double_period size hits
  let a : Int := if r < d then d - r else 0
  have a0 : 0 ≤ a ∧ a < 2 * Q ∧ 0 ≤ r - d + a ∧ r - d + a < 2 * Q := by
    unfold a
    split <;> omega
  have per : repeats (fun i => g (r - d + i)) p := by
    intro i
    change g (r - d + (i + p)) = g (r - d + i)
    rw [← Int.add_assoc, gp]
  have same : g = (fun i => g (r - d + i)) := by
    apply propagate pl gp per a
    intro i il iu
    rw [agree i (by omega) (by omega), agree (r - d + i) (by omega) (by omega),
       ends i (by omega) (by omega) (.inl (by omega)), h _ (by omega) (by omega)]
    congr 1
    omega
  refine ⟨rl, ru, ?_⟩
  intro j jl ju
  by_cases near : j < 4 * Q ∨ start Q N - 4 * Q ≤ j
  · exact ends j jl ju near
  have le : 0 ≤ r - d + j := by omega
  have lt : r - d + j < start Q N := by omega
  calc
    X j = g j := (agree j jl ju).symm
    _ = g (r - d + j) := congrFun same j
    _ = Y (Q + r + j) := by
      rw [agree _ le lt, h _ le lt]
      congr 1
      omega

end DiscreteTheory.Rows
