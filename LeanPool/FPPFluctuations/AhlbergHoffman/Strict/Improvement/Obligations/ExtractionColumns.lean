/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionColumnsAux

/-!
# Distinct columns of the integer walk of the wall indices (Part V, Section 8.3)

Source: Part V, Section 8.3 ("Distinct columns"). Deterministic and generic: the integer walk of the
wall indices.
`v h` is the wall index of the cut `x_h`, `0 ≤ h ≤ m` (`v_h = ⌊ξ₁(x_h) + 1/2⌋`), `jn = j_n`, `Bad =
𝓘₀ ∪ R` is the set of pieces
replaced by jumps, `q` bounds the number of unit wall steps of a piece. A piece `i ∉ Bad` has `q_i =
v_{i+1} - v_i ∈ [1, q]` positive
unit steps (hypothesis `hv`: "its terminal wall index exceeds the initial one" and `q_i ≤ q`, Part
V, Section 8.3). The integer walk
starts at `0`, jumps to `v_0`, runs through the pieces (unit steps, or the jump `v_i → v_{i+1}` for
`i ∈ Bad`) and jumps from
`v_m` to `jn`. With `P` and `D` the sums of the positive and of the negative jump magnitudes
(including the two terminal
jumps) the paper's scan (the first-crossing identity (8.3), `firstLevels`, applied to this walk)
shows:
the set `Crec` of pieces outside `Bad` that contain a rejected unit step (one whose first-crossing
interval is empty) has
`|Crec| ≤ D`; for the pieces `G = {0, …, m-1} ∖ (Bad ∪ Crec)` the columns `Ico (v i) (v (i+1))` (the
link of the unit step from
wall `j` to wall `j+1` has column `j`) lie in `𝒥_n = {0, …, jn - 1}`, are increasing (hence
distinct) and omit at most
`P + q D` columns of `𝒥_n` (a discarded piece loses at most `q` candidates).
In the application `Bad = 𝓘₀ ∪ R` and `𝓘 = (𝓘₀ ∪ 𝒞_rec) ∖ R`, so `G = {0, …, m-1} ∖ (R ∪ 𝓘)` and
`|𝓘| ≤ |𝓘₀| + D`
(Part V, Section 8.3); the bounds on `P + D` (jump magnitudes `O(K)`) give (8.8) (first line). Uses
`firstLevels`.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Strict.Improvement

/-- The one-pass scan of the integer wall walk: rejected pieces, increasing distinct columns and the
omission bound
(Part V, Section 8.3). -/
theorem extraction_columns (m q : ℕ) (v : ℕ → ℤ) (jn : ℤ) (Bad : Finset ℕ) (hBad : Bad ⊆
Finset.range m)
    (hv : ∀ i < m, i ∉ Bad → 1 ≤ v (i + 1) - v i ∧ v (i + 1) - v i ≤ (q : ℤ)) :
    ∃ Crec : Finset ℕ, Crec ⊆ Finset.range m \ Bad ∧
      ((Crec.card : ℤ) ≤ max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i + 1)) 0 + max (v m - jn) 0) ∧
      (∀ i ∈ Finset.range m \ (Bad ∪ Crec), Finset.Ico (v i) (v (i + 1)) ⊆ Finset.Ico 0 jn) ∧
      (∀ i ∈ Finset.range m \ (Bad ∪ Crec), ∀ i' ∈ Finset.range m \ (Bad ∪ Crec), i < i' → v (i + 1)
      ≤ v i') ∧
      (((Finset.Ico 0 jn \ (Finset.range m \ (Bad ∪ Crec)).biUnion
          (fun i => Finset.Ico (v i) (v (i + 1)))).card : ℤ) ≤
        (max (v 0) 0 + ∑ i ∈ Bad, max (v (i + 1) - v i) 0 + max (jn - v m) 0) +
          (q : ℤ) * (max (-v 0) 0 + ∑ i ∈ Bad, max (v i - v (i + 1)) 0 + max (v m - jn) 0)) := by
  exact ExtractionColumnsAux.main m q v jn Bad hBad hv

end AhlbergHoffman.Strict.Improvement
