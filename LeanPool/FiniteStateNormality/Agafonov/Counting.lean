/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Selector

/-!
# Counting
-/

@[expose] public section

namespace Agafonov.Selector
variable {α : Type u} {Q : Type v}

/-- Number of accepting pre-read states along this finite run. -/
def keptCount (M : Selector α Q) (q : Q) : List α → Nat
  | [] => 0
  | a :: u => (if M.keep q then 1 else 0) + M.keptCount (M.step q a) u

/-- Number of transitions selected by the machine whose letter satisfies `p`. -/
def keptCountP (M : Selector α Q) (p : α → Bool) (q : Q) : List α → Nat
  | [] => 0
  | a :: u => (if M.keep q && p a then 1 else 0) + M.keptCountP p (M.step q a) u

/-- The denominator for selected frequencies is exactly the selecting-state count. -/
theorem select_length_eq_keptCount (M : Selector α Q) (q : Q) (u : List α) :
    (M.select q u).length = M.keptCount q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q <;> simp [select, keptCount, h, ih, Nat.add_comm]

/-- The numerator for selected frequencies is the selected transition count. -/
theorem select_countP_eq_keptCountP (M : Selector α Q) (p : α → Bool)
    (q : Q) (u : List α) :
    (M.select q u).countP p = M.keptCountP p q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q <;> cases hp : p a <;>
      simp [select, keptCountP, h, hp, ih, Nat.add_comm]

/-- Count accumulation respects a split of the input, including the changed state. -/
theorem keptCount_append (M : Selector α Q) (q : Q) (u v : List α) :
    M.keptCount q (u ++ v) = M.keptCount q u + M.keptCount (M.run q u) v := by
  simp only [← select_length_eq_keptCount, select_append, List.length_append]

/-- Selected letters satisfying a predicate cannot outnumber all selected letters. -/
theorem keptCountP_le_keptCount (M : Selector α Q) (p : α → Bool)
    (q : Q) (u : List α) : M.keptCountP p q u ≤ M.keptCount q u := by
  rw [← select_countP_eq_keptCountP, ← select_length_eq_keptCount]
  exact List.countP_le_length

end Agafonov.Selector
