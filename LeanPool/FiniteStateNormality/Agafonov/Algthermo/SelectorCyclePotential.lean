/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectorCycles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Potentials on closed selector classes

The centered reward of a finite run is a graph coboundary precisely
when every closed run has zero centered reward. This yields a bound
uniform over all finite words and all starting states in a closed class.
-/

@[expose] public section



namespace Agafonov.Algthermo

open scoped BigOperators
noncomputable section

/-- Accumulated state reward, charged before reading each letter. -/
private def walkCost {α Q : Type} (step : Q → α → Q)
    (weight : Q → ℝ) (s : Q) : List α → ℝ
  | [] => 0
  | a :: w => weight s + walkCost step weight (step s a) w

private theorem walkCost_append {α Q : Type}
    (step : Q → α → Q) (weight : Q → ℝ)
    (s : Q) (u v : List α) :
    walkCost step weight s (u ++ v) =
      walkCost step weight s u +
        walkCost step weight (u.foldl step s) v := by
  induction u generalizing s with
  | nil =>
      simp [walkCost]
  | cons a u ih =>
      change weight s + walkCost step weight (step s a) (u ++ v) =
        (weight s + walkCost step weight (step s a) u) +
          walkCost step weight (u.foldl step (step s a)) v
      rw [ih]
      ring

/-- Vanishing closed-walk costs determine a potential on a finite
strongly connected class, with no restriction on transient states. -/
private theorem graph_potential_of_cycles {α Q : Type}
    (step : Q → α → Q) (weight : Q → ℝ) (C : Finset Q)
    (hclass : ClosedLetterClass step C)
    (hzero : ∀ s ∈ C, ∀ w : List α,
      w.foldl step s = s → walkCost step weight s w = 0) :
    ∃ h : Q → ℝ, ∀ s ∈ C, ∀ a,
      weight s = h s - h (step s a) := by
  classical
  obtain ⟨base, hbase⟩ := hclass.1
  have hreach : ∀ s : Q, ∃ u : List α,
      s ∈ C → u.foldl step base = s := by
    intro s
    by_cases hs : s ∈ C
    · obtain ⟨u, hu⟩ := hclass.2.2 base hbase s hs
      exact ⟨u, fun _ => hu⟩
    · refine ⟨[], ?_⟩
      intro hs'
      exact (hs hs').elim
  choose route hroute using hreach
  let potential : Q → ℝ :=
    fun s => -walkCost step weight base (route s)
  refine ⟨potential, ?_⟩
  intro s hs a
  have hnext : step s a ∈ C := hclass.2.1 s hs a
  obtain ⟨back, hback⟩ := hclass.2.2 (step s a) hnext base hbase
  have hloopA :
      ((route s ++ [a]) ++ back).foldl step base = base := by
    rw [List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, hroute s hs]
    exact hback
  have hloopB :
      (route (step s a) ++ back).foldl step base = base := by
    rw [List.foldl_append, hroute (step s a) hnext]
    exact hback
  have hcostA :
      walkCost step weight base (route s) + weight s +
        walkCost step weight (step s a) back = 0 := by
    calc
      _ = walkCost step weight base ((route s ++ [a]) ++ back) := by
        rw [walkCost_append, walkCost_append]
        simp [walkCost, List.foldl_append, hroute s hs, add_assoc]
      _ = 0 := hzero base hbase _ hloopA
  have hcostB :
      walkCost step weight base (route (step s a)) +
        walkCost step weight (step s a) back = 0 := by
    calc
      _ = walkCost step weight base (route (step s a) ++ back) := by
        rw [walkCost_append, hroute (step s a) hnext]
      _ = 0 := hzero base hbase _ hloopB
  have hsum :
      (walkCost step weight base (route s) + weight s) +
          walkCost step weight (step s a) back =
        walkCost step weight base (route (step s a)) +
          walkCost step weight (step s a) back := by
    calc
      _ = 0 := hcostA
      _ = _ := hcostB.symm
  have hdiff :
      walkCost step weight base (route s) + weight s =
        walkCost step weight base (route (step s a)) :=
    add_right_cancel hsum
  dsimp [potential]
  calc
    weight s =
        (walkCost step weight base (route s) + weight s) -
          walkCost step weight base (route s) := by ring
    _ = walkCost step weight base (route (step s a)) -
          walkCost step weight base (route s) := by rw [hdiff]
    _ = -walkCost step weight base (route s) -
          -walkCost step weight base (route (step s a)) := by ring

/-- The potential telescopes along any word staying in the class. -/
private theorem graph_potential_walk {α Q : Type}
    (step : Q → α → Q) (weight : Q → ℝ) (C : Finset Q)
    (hclass : ClosedLetterClass step C) (h : Q → ℝ)
    (hpot : ∀ s ∈ C, ∀ a, weight s = h s - h (step s a)) :
    ∀ s ∈ C, ∀ w : List α,
      walkCost step weight s w = h s - h (w.foldl step s) := by
  intro s hs w
  induction w generalizing s with
  | nil =>
      simp [walkCost]
  | cons a w ih =>
      have hn : step s a ∈ C := hclass.2.1 s hs a
      change weight s + walkCost step weight (step s a) w =
        h s - h (w.foldl step (step s a))
      rw [hpot s hs a, ih (step s a) hn]
      ring

private theorem selector_run_foldl {α Q : Type}
    (S : Selector α Q) (s : Q) (w : List α) :
    S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

/-- Centered selection count is exactly the sum of pre-read rewards. -/
private theorem walkCost_selector {α Q : Type}
    (S : Selector α Q) (δ : ℝ) (s : Q) (w : List α) :
    walkCost S.step
        (fun z => (if S.keep z then (1 : ℝ) else 0) - δ) s w =
      ((S.select s w).length : ℝ) - δ * (w.length : ℝ) := by
  induction w generalizing s with
  | nil =>
      simp [walkCost, Selector.select]
  | cons a w ih =>
      cases hs : S.keep s <;>
        simp [walkCost, Selector.select, hs, ih (S.step s a)] <;> ring

/-- On every reachable closed class with a retained state, the common
cycle ratio is equivalent to a pre-read edge potential. -/
theorem selectorCycleBalance_iff_potential {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) :
    SelectorCycleBalance S ↔
      ∀ C : Finset (Fin q), ClosedLetterClass S.step C →
        (∃ w, S.run S.start w ∈ C) →
        (∃ s ∈ C, S.keep s = true) →
        ∃ δ : ℝ, 0 < δ ∧ ∃ h : Fin q → ℝ,
          ∀ s ∈ C, ∀ a,
            (if S.keep s then (1 : ℝ) else 0) - δ =
              h s - h (S.step s a) := by
  constructor
  · intro hbalance C hclass hreach hkept
    obtain ⟨δ, hδ, hcycle⟩ := hbalance C hclass hreach hkept
    refine ⟨δ, hδ, ?_⟩
    apply graph_potential_of_cycles S.step
      (fun z : Fin q => (if S.keep z then (1 : ℝ) else 0) - δ)
      C hclass
    intro s hs w hloop
    rw [walkCost_selector S δ s w]
    by_cases hempty : w = []
    · subst w
      simp [Selector.select]
    · have hrun : S.run s w = s := by
        rw [selector_run_foldl S s w]
        exact hloop
      rw [hcycle s hs w hempty hrun]
      ring
  · intro hpotentials C hclass hreach hkept
    obtain ⟨δ, hδ, h, hpot⟩ :=
      hpotentials C hclass hreach hkept
    refine ⟨δ, hδ, ?_⟩
    intro s hs w _ hrun
    have hloop : w.foldl S.step s = s := by
      rw [← selector_run_foldl S s w]
      exact hrun
    have hcost := graph_potential_walk S.step
      (fun z : Fin q => (if S.keep z then (1 : ℝ) else 0) - δ)
      C hclass h hpot s hs w
    rw [hloop, sub_self] at hcost
    rw [walkCost_selector S δ s w] at hcost
    exact sub_eq_zero.mp hcost

/-- A potential bounds the discrepancy of every finite selected word,
uniformly over all initial states in the closed class. -/
theorem selectorCycle_word_discrepancy {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hclass : ClosedLetterClass S.step C) (δ : ℝ)
    (h : Fin q → ℝ)
    (hpot : ∀ s ∈ C, ∀ a,
      (if S.keep s then (1 : ℝ) else 0) - δ =
        h s - h (S.step s a)) :
    ∃ B : ℝ, ∀ s ∈ C, ∀ w : List (Fin 2),
      |((S.select s w).length : ℝ) - δ * (w.length : ℝ)| ≤ B := by
  classical
  let R : ℝ := ∑ z : Fin q, |h z|
  have hbound (z : Fin q) : |h z| ≤ R := by
    change |h z| ≤ ∑ t : Fin q, |h t|
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin q)))
      (f := fun t : Fin q => |h t|)
      (fun t _ => abs_nonneg (h t))
      (Finset.mem_univ z)
  refine ⟨2 * R, ?_⟩
  intro s hs w
  have hcost := graph_potential_walk S.step
    (fun z : Fin q => (if S.keep z then (1 : ℝ) else 0) - δ)
    C hclass h hpot s hs w
  rw [walkCost_selector S δ s w] at hcost
  rw [hcost]
  calc
    |h s - h (w.foldl S.step s)| ≤
        |h s| + |h (w.foldl S.step s)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (h s) (-h (w.foldl S.step s)))
    _ ≤ R + R := add_le_add (hbound s) (hbound _)
    _ = 2 * R := by ring

/-- A balanced class has a common positive slope and one uniform
discrepancy bound for every word read inside the class. -/
theorem selectorCycleBalance_word_discrepancy {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S)
    (C : Finset (Fin q)) (hclass : ClosedLetterClass S.step C)
    (hreach : ∃ w, S.run S.start w ∈ C)
    (hkept : ∃ s ∈ C, S.keep s = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ,
      ∀ s ∈ C, ∀ w : List (Fin 2),
        |((S.select s w).length : ℝ) - δ * (w.length : ℝ)| ≤ B := by
  obtain ⟨δ, hδ, h, hpot⟩ :=
    (selectorCycleBalance_iff_potential S).mp hbalance C hclass hreach hkept
  exact ⟨δ, hδ, selectorCycle_word_discrepancy S C hclass δ h hpot⟩

/-- Preservation at every positive head count entails preservation
from the intersection of all those input classes at head count two. -/
theorem allRanks_to_allHeads {q : ℕ}
    (S : Selector (Fin 2) (Fin q))
    (h : ∀ r : ℕ, 0 < r →
      OneHeadPreserves S (DimensionNormal r) (DimensionNormal r)) :
    OneHeadPreserves S AllHeadNormal (DimensionNormal 2) := by
  intro x hx
  exact h 2 (by omega) x (hx 2 (by omega))

end
end Agafonov.Algthermo
