/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Helper lemmas for `firstLevels`

Facts about the running maximum `M i = max_{k ≤ i} p k` of a real walk, given as the defining
hypothesis
`hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)`, and the six assertions of `firstLevels` one by one:
the first-crossing
length is a positive part, the first-crossing intervals are ordered and partition `(p 0, p m]`,
their lengths telescope
to `(p m - p 0)⁺`, and the identity `(8.3)` with its bound by the negative variation.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.FirstLevelsAux

variable {p M : ℕ → ℝ}

/-- Every earlier value of the walk is at most the running maximum. -/
theorem le_M (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) {k i : ℕ} (h : k ≤ i) : p k ≤ M i :=
  (hM i).2 ⟨k, h, rfl⟩

/-- The running maximum is attained at an earlier time. -/
theorem exists_eq_M (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (i : ℕ) :
    ∃ k ≤ i, p k = M i := by
  obtain ⟨k, hk, e⟩ := (hM i).1
  exact ⟨k, hk, e⟩

/-- The running maximum at time `0` is the initial value. -/
theorem M_zero (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) : M 0 = p 0 := by
  obtain ⟨k, hk, e⟩ := exists_eq_M hM 0
  have : k = 0 := by omega
  subst this
  exact e.symm

/-- The running maximum is monotone. -/
theorem M_mono (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) {i j : ℕ} (h : i ≤ j) : M i ≤ M j := by
  obtain ⟨k, hk, e⟩ := exists_eq_M hM i
  rw [← e]
  exact le_M hM (hk.trans h)

/-- The recursion for the running maximum. -/
theorem M_succ (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (i : ℕ) :
    M (i + 1) = max (M i) (p (i + 1)) := by
  apply le_antisymm
  · obtain ⟨k, hk, e⟩ := exists_eq_M hM (i + 1)
    rw [← e]
    rcases Nat.lt_or_ge k (i + 1) with h | h
    · exact le_max_of_le_left (le_M hM (by omega))
    · have : k = i + 1 := by omega
      subst this
      exact le_max_right _ _
  · exact max_le (M_mono hM (Nat.le_succ i)) (le_M hM le_rfl)

/-- Real-number identity behind `length_eq`. -/
theorem length_aux (a b c : ℝ) : max 0 (min b c - a) = min b (max a c) - min b a := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The first-crossing length at step `i` is the increment of the capped running maximum. -/
theorem length_eq (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m i : ℕ) :
    max 0 (min (p m) (p (i + 1)) - M i) = min (p m) (M (i + 1)) - min (p m) (M i) := by
  rw [M_succ hM]
  exact length_aux _ _ _

/-- The first-crossing length is at most the positive part of the step. -/
theorem part1 (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m i : ℕ) :
    max 0 (min (p m) (p (i + 1)) - M i) ≤ max (p (i + 1) - p i) 0 := by
  have h1 : p i ≤ M i := le_M hM le_rfl
  have h2 : min (p m) (p (i + 1)) ≤ p (i + 1) := min_le_right _ _
  refine max_le (le_max_of_le_right le_rfl) (le_max_of_le_left ?_)
  linarith

/-- The first-crossing intervals are ordered. -/
theorem part2 (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m : ℕ) {i j : ℕ} (hij : i < j)
    {x y : ℝ} (hx : x ∈ Set.Ioc (M i) (min (p m) (p (i + 1))))
    (hy : y ∈ Set.Ioc (M j) (min (p m) (p (j + 1)))) : x < y := by
  have h1 : x ≤ p (i + 1) := hx.2.trans (min_le_right _ _)
  have h2 : p (i + 1) ≤ M j := le_M hM (by omega)
  exact lt_of_le_of_lt (h1.trans h2) hy.1

/-- Each level strictly above the start and at most the end lies in the interval of its first upward
crossing.
-/
theorem exists_first (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc (p 0) (p m)) :
    ∃ i ∈ Finset.range m, x ∈ Set.Ioc (M i) (min (p m) (p (i + 1))) := by
  classical
  have hex : ∃ k, x ≤ p k := ⟨m, hx.2⟩
  have hspec : x ≤ p (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, p j < x := fun j hj => not_le.mp (Nat.find_min hex hj)
  have hkm : Nat.find hex ≤ m := Nat.find_min' hex hx.2
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    exact absurd hx.1 (not_lt.mpr hspec)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hspec' : x ≤ p (i + 1) := by
    rw [hi] at hspec
    exact hspec
  refine ⟨i, Finset.mem_range.mpr (by omega), ?_, le_min hx.2 hspec'⟩
  obtain ⟨l, hl, e⟩ := exists_eq_M hM i
  rw [← e]
  exact hmin l (by omega)

/-- The first-crossing intervals cover `(p 0, p m]`. -/
theorem part3 (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m : ℕ) :
    (⋃ i ∈ Finset.range m, Set.Ioc (M i) (min (p m) (p (i + 1)))) = Set.Ioc (p 0) (p m) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, -, hi1, hi2⟩
    exact ⟨lt_of_le_of_lt (le_M hM (Nat.zero_le i)) hi1, hi2.trans (min_le_left _ _)⟩
  · intro hx
    exact exists_first hM m hx

/-- The first-crossing lengths telescope to the positive part of the net displacement. -/
theorem part4 (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m : ℕ) :
    ∑ i ∈ Finset.range m, max 0 (min (p m) (p (i + 1)) - M i) = max (p m - p 0) 0 := by
  simp_rw [length_eq hM m]
  rw [Finset.sum_range_sub (fun i => min (p m) (M i)) m, M_zero hM]
  have h1 : p m ≤ M m := le_M hM le_rfl
  rw [min_eq_left h1]
  rcases le_total (p m) (p 0) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- The identity `(8.3)`: the defect of the first-crossing lengths. -/
theorem part5 (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) (m : ℕ) :
    ∑ i ∈ Finset.range m, (max (p (i + 1) - p i) 0 - max 0 (min (p m) (p (i + 1)) - M i)) =
      ∑ i ∈ Finset.range m, max (p (i + 1) - p i) 0 - max (p m - p 0) 0 := by
  rw [Finset.sum_sub_distrib, part4 hM m]

/-- The positive variation minus the net positive displacement is bounded by the negative variation.
-/
theorem part6 (p : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, max (p (i + 1) - p i) 0 - max (p m - p 0) 0 ≤
      ∑ i ∈ Finset.range m, max (p i - p (i + 1)) 0 := by
  have h1 : ∀ i ∈ Finset.range m,
      max (p (i + 1) - p i) 0 - max (p i - p (i + 1)) 0 = p (i + 1) - p i := by
    intro i _
    rcases le_total (p i) (p (i + 1)) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have h2 : ∑ i ∈ Finset.range m, max (p (i + 1) - p i) 0 -
      ∑ i ∈ Finset.range m, max (p i - p (i + 1)) 0 = p m - p 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_range_sub p m]
  have h3 : p m - p 0 ≤ max (p m - p 0) 0 := le_max_left _ _
  linarith

end AhlbergHoffman.Strict.Improvement.FirstLevelsAux
