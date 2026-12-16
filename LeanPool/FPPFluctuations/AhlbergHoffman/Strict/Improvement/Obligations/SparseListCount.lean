/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparseListCountAux

/-!
# Counting lists with bounded travel

Source: Part V, Section 6.1. The number of lists `(z₁, …, z_ℓ)` of lattice sites with `z₀ = 0` and
`∑ |z_i - z_{i-1}|₁ ≤ R` is at most `(C (R+1)/ℓ)^{2ℓ}` for `1 ≤ ℓ ≤ R + 1`. (Lists that cannot occur
along a
path, and lists with repeated sites, are counted too: this only enlarges the count, Part V, Section
6.1.) The cost of a list is
the initial distance from the origin plus the sum of the successive distances, written with
`List.zipWith`
against the list shifted by the origin. Used by `sparse_path`.
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- Counting lists of sites with a budget on their total `ℓ¹` travel (Part V, Section 6.1): at most
`(C (R+1)/ℓ)^{2ℓ}` lists of length `ℓ ∈ [1, R+1]` (finiteness is part of the claim, so that `ncard`
  is the
true cardinality). -/
theorem sparse_list_count :
    ∃ C : ℝ, 0 < C ∧ ∀ R ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ R + 1 →
      {l : List (ℤ × ℤ) | l.length = ℓ ∧
        (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤ (R :
        ℤ)}.Finite ∧
      (({l : List (ℤ × ℤ) | l.length = ℓ ∧
        (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤ (R :
        ℤ)}.ncard : ℕ) : ℝ)
        ≤ (C * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ) := by
  exact ⟨9, by norm_num, fun R ℓ h1 h2 => SparseListCount.bound R ℓ h1 h2⟩

end AhlbergHoffman.Strict.Improvement
