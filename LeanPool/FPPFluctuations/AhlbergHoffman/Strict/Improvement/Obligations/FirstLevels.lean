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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstLevelsAux

/-!
# The first upward crossings of levels (`links:first-levels`)

Source: Part V, Section 8.2. For a real walk `p_0, …, p_m` put `M_i = max_{k ≤ i} p_k`. The part of
step `i` that first
reaches levels between the endpoints is `I_i = (M_i, min {p_m, p_{i+1}}]` (of length `max 0 (min
{p_m, p_{i+1}} - M_i)`, zero
if the right endpoint is at most the left). The intervals occur in increasing order and partition
`(p_0, p_m]` (empty for
`p_m ≤ p_0`): each intermediate level belongs to its first upward crossing. Hence, with `Δp_i =
p_{i+1} - p_i`,
`∑_i {(Δp_i)⁺ - |I_i|} = ∑_i (Δp_i)⁺ - (p_m - p_0)⁺ ≤ ∑_i (Δp_i)⁻` and every summand on the left is
nonnegative (Part V, Section 8.3).
The running maximum is a defining hypothesis `hM` (`M i` is the greatest of `p 0, …, p i`), not a
conclusion.
Used by `orderedPieces` for the two contact coordinates and by `extraction_columns` for the integer
wall indices.
No dependencies.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- The first-crossing intervals of a real walk: nonnegative summands, increasing order, partition
of `(p₀, p_m]`, total
length `(p_m - p₀)⁺`, and the identity `(8.3)` with its bound by the negative variation (Part V,
  Section 8.2). -/
theorem firstLevels (p : ℕ → ℝ) (m : ℕ) (M : ℕ → ℝ) (hM : ∀ i, IsGreatest (p '' Set.Iic i) (M i)) :
    (∀ i < m, max 0 (min (p m) (p (i + 1)) - M i) ≤ max (p (i + 1) - p i) 0) ∧
    (∀ i < m, ∀ j < m, i < j → ∀ x ∈ Set.Ioc (M i) (min (p m) (p (i + 1))),
      ∀ y ∈ Set.Ioc (M j) (min (p m) (p (j + 1))), x < y) ∧
    (⋃ i ∈ Finset.range m, Set.Ioc (M i) (min (p m) (p (i + 1)))) = Set.Ioc (p 0) (p m) ∧
    ∑ i ∈ Finset.range m, max 0 (min (p m) (p (i + 1)) - M i) = max (p m - p 0) 0 ∧
    ∑ i ∈ Finset.range m, (max (p (i + 1) - p i) 0 - max 0 (min (p m) (p (i + 1)) - M i)) =
      ∑ i ∈ Finset.range m, max (p (i + 1) - p i) 0 - max (p m - p 0) 0 ∧
    ∑ i ∈ Finset.range m, max (p (i + 1) - p i) 0 - max (p m - p 0) 0 ≤
      ∑ i ∈ Finset.range m, max (p i - p (i + 1)) 0 := by
  refine ⟨fun i _ => FirstLevelsAux.part1 hM m i, ?_, FirstLevelsAux.part3 hM m,
    FirstLevelsAux.part4 hM m, FirstLevelsAux.part5 hM m, FirstLevelsAux.part6 p m⟩
  intro i _ j _ hij x hx y hy
  exact FirstLevelsAux.part2 hM m hij hx hy

end AhlbergHoffman.Strict.Improvement
