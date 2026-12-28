/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Translate

/-!
# Comparisons near the ends of two overlapping copies

Equality tests in a consecutive window of candidate starting positions.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- Agreement at the selected prefix and suffix of the pattern. -/
def testEnds (X Y : Int → α) (n f left right : Int) : Prop :=
  ∀ t, 0 ≤ t → t < n → t < left ∨ n - right ≤ t → X t = Y (f + t)

/-- The candidate matches at every position of the length-n pattern. -/
def copyAt (X Y : Int → α) (n f : Int) : Prop :=
  ∀ t, 0 ≤ t → t < n → X t = Y (f + t)

theorem bridge {X Y : Int → α} {n d e : Int}
    (h : copyAt X Y n d) (k : copyAt X Y n e)
    (lt : d < e) (size : e - d ≤ n) :
    ∃ g : Int → α, repeats g (e - d) ∧
      ∀ t, d ≤ t → t < e + n → g t = Y t := by
  have part : segment Y e (n - (e - d)) (e - d) := by
    intro t lo hi
    have hd := h (t - d) (by omega) (by omega)
    have he := k (t - d) (by omega) (by omega)
    rw [show d + (t - d) = t by omega] at hd
    rw [show t + (e - d) = e + (t - d) by omega, ← he, hd]
  obtain ⟨g, gp, b⟩ := extend (by omega) (by omega) part
  exact ⟨g, gp, fun t l r => b t (by omega) (by omega)⟩

/-- Two hits and the proposed start need only span B+1 steps.
    Neither the length of the word nor the size of the ambient table is fixed. -/
theorem span_test {X Y : Int → α} {n d e f B : Int}
    (h : copyAt X Y n d) (k : copyAt X Y n e)
    (lt : d < e) (gap : e - d ≤ B + 1) (lo : e - f ≤ B + 1) (hi : f - d ≤ B + 1)
    (ends : testEnds X Y n f B B) : copyAt X Y n f := by
  intro t tl tu
  by_cases endpt : t < B ∨ n - B ≤ t
  · exact ends t tl tu endpt
  obtain ⟨g, gp, agree⟩ := bridge h k lt (by omega)
  let a : Int := if f < d then d - f else if e < f then n - (f - d) + 1 else 0
  have transfer (j : Int) (jl : 0 ≤ j) (jr : j < n)
      (l : d ≤ f + j) (r : f + j < e + n) (u : j < B ∨ n - B ≤ j) :
      g (d + j) = g (f + j) := by
    rw [agree (d + j) (by omega) (by omega), agree (f + j) l r,
      ← h j jl jr, ends j jl jr u]
  have same := one_missing (by omega) gp (d + a) (f - d) (by
    intro i il ir
    rw [show i = d + (i - d) by omega, show d + (i - d) + (f - d) = f + (i - d) by omega]
    by_cases lower : f < d
    · simp only [a, ite_eq_left lower] at il ir
      exact transfer _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
    by_cases upper : e < f
    · simp only [a, ite_eq_right lower, ite_eq_left upper] at il ir
      exact transfer _ (by omega) (by omega) (by omega) (by omega) (.inr (by omega))
    simp only [a, ite_eq_right lower, ite_eq_right upper] at il ir
    exact transfer _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega)))
  have z := same (d + t)
  rw [show d + t + (f - d) = f + t by omega, agree _ (by omega) (by omega),
      agree _ (by omega) (by omega)] at z
  exact (h t tl tu).trans z

end DiscreteTheory.Rows
