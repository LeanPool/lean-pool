/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Covered

/-!
# Positions forced by an individual candidate start

A mask specific to a single start can be much smaller.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {X Y : Int → α} {n D k : Nat}

/-- Reliability for a single prescribed candidate start f. -/
def reliableAt (α : Type u) (n D K f : Nat) (S : Int → Prop) : Prop :=
  ∀ (X Y : Int → α), manyCopies X Y n D K →
    reads X Y n f S → copyAt X Y n f

/-- The positions forced by the two boundary obstructions under k + 1 promised hits. -/
def mustRead (n D k f : Nat) (t : Int) : Prop :=
  n ≤ D - k ∨ (f : Int) + t + k < D ∨ (n : Int) + k ≤ f + t

/-- The mandatory positions together with the possible alternating obstruction. -/
def localRule (n D k f : Nat) (S : Int → Prop) : Prop :=
  (∀ t : Int, 0 ≤ t → t < n → mustRead n D k f t → S t) ∧
    (D - k < n → D = 2 * k → f = k → k % 2 = 1 → ∃ j : Int, 0 ≤ j ∧ j < n ∧ S j)

namespace Run

variable (r : Run X Y n D k)

theorem left_slack (two : 2 ≤ k) : r.a 0 + r.p + k ≤ D + 1 := by
  have := r.sep 0 (by omega)
  have := r.jump 1 r.positive (0 + 1) k (by omega) (by omega)
  have := r.pos k (by omega)
  simp only [Nat.one_mul] at *
  omega

theorem right_slack (two : 2 ≤ k) : r.p + k ≤ r.a k + 1 := by
  have := r.sep 0 (by omega)
  have := r.jump 1 r.positive (0 + 1) k (by omega) (by omega)
  simp only [Nat.one_mul] at *
  omega

theorem central (f : Nat) (two : 2 ≤ k)
    (tightL : D + 1 < f + k + r.p) (tightR : f + 1 < k + r.p) (large : 2 ≤ r.p) :
    (∃ i, i ≤ k ∧ r.a i = f) ∨ (D = 2 * k ∧ f = k ∧ k % 2 = 1 ∧ r.p = 2) := by
  have bound := r.pos k (by omega)
  have s0 := r.sep 0 (by omega)
  have s1 := r.sep (0 + 1) (by omega)
  have tail := r.jump 2 large (0 + 1 + 1) k two (by omega)
  by_cases small : k = 2
  · left
    refine ⟨0 + 1, by omega, ?_⟩
    omega
  have parity : r.p = 2 := by
    by_contra big
    have := r.jump 3 (by omega) (0 + 1 + 1) k two (by omega)
    omega
  by_cases odd : k % 2 = 1
  · right
    omega
  left
  refine ⟨k / 2, by omega, ?_⟩
  have := r.jump 2 large 0 (k / 2) (by omega) (by omega)
  have := r.jump 2 large (k / 2) k (by omega) (by omega)
  omega

/-- Either the candidate is known to occur, or the mask includes a
    contiguous run of p-1 comparisons within the union of copies. -/
theorem test_run (two : 2 ≤ k) (long : D - k < n) (f : Nat) (valid : f ≤ D)
    {S : Int → Prop} (rule : localRule n D k f S) :
    (∃ i, i ≤ k ∧ r.a i = f) ∨
    ∃ a : Int, ∀ j, a ≤ j → j < a + r.p - 1 →
      0 ≤ j ∧ j < n ∧ r.a 0 ≤ (f : Int) + j ∧ (f : Int) + j < (r.a k : Int) + n ∧ S j := by
  have l := r.left_slack two
  have h := r.right_slack two
  by_cases low : f < r.a 0
  · right
    refine ⟨(r.a 0 : Int) - f, ?_⟩
    intro j jl ju
    exact ⟨by omega, by omega, by omega, by omega,
      rule.1 j (by omega) (by omega) (Or.inr (.inl (by omega)))⟩
  by_cases high : r.a k < f
  · right
    refine ⟨(r.a k : Int) + n - f - r.p + 1, ?_⟩
    intro j jl ju
    exact ⟨by omega, by omega, by omega, by omega,
      rule.1 j (by omega) (by omega) (Or.inr (.inr (by omega)))⟩
  have per := (r.gap_le two long 0 (by omega)).1
  by_cases first : f + k + r.p ≤ D + 1
  · right
    refine ⟨0, ?_⟩
    intro j jl ju
    exact ⟨by omega, by omega, by omega, by omega,
      rule.1 j (by omega) (by omega) (Or.inr (.inl (by omega)))⟩
  by_cases last : k + r.p ≤ f + 1
  · right
    refine ⟨(n : Int) - r.p + 1, ?_⟩
    intro j jl ju
    exact ⟨by omega, by omega, by omega, by omega,
      rule.1 j (by omega) (by omega) (Or.inr (.inr (by omega)))⟩
  by_cases trivial : r.p ≤ 1
  · exact Or.inr ⟨0, fun j jl ju => by omega⟩
  rcases r.central f two (by omega) (by omega) (by omega) with hit | ⟨a, b, c, d⟩
  · exact Or.inl hit
  obtain ⟨t, tl, tu, s⟩ := rule.2 long a b c
  refine Or.inr ⟨t, fun j jl ju => ?_⟩
  rw [show j = t by omega]
  exact ⟨tl, tu, by omega, by omega, s⟩

end Run
end DiscreteTheory.Rows
