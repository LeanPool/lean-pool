/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Algebra.BigOperators.Intervals
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowRecordedTravelAux

/-!
# Travel of the recorded sites

Source: Part V, Section 6.3 ("Record the first row in each full block. All recorded sites can be
visited from `(0,0)` in at most
`D + δ₀ N` unit steps.").
Deterministic. For a row list `k : ℕ → ℤ` with variation `|k 0| + ∑_{i=1}^{N-1} |k i - k (i-1)| ≤ δ
N`, block length `b` and `D = ⌊N/b⌋`,
the list of recorded sites `(v, k (v b))`, `0 ≤ v < D`, has distinct entries and its cost (the `ℓ¹`
distance from the origin to the
first site plus the sum of the successive `ℓ¹` distances, in the form used by `sparse_path`) is at
most `D + δ N`.
Used by `row_concentration`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The recorded first rows of the full blocks are visited in at most `D + δ N` unit steps (Part V,
Section 6.3).
-/
theorem row_recorded_travel (b N : ℕ) (hb : 0 < b) (k : ℕ → ℤ) (δ : ℝ)
    (hvar : ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ * N) :
    ((List.range (N / b)).map fun v : ℕ => ((v : ℤ), k (v * b))).Nodup ∧
      (((List.zipWith (fun a c : ℤ × ℤ => |a.1 - c.1| + |a.2 - c.2|)
          ((List.range (N / b)).map fun v : ℕ => ((v : ℤ), k (v * b)))
          ((0, 0) :: (List.range (N / b)).map fun v : ℕ => ((v : ℤ), k (v * b)))).sum : ℤ) : ℝ) ≤
        ((N / b : ℕ) : ℝ) + δ * N := by
  have hDb : N / b * b ≤ N := Nat.div_mul_le_self N b
  refine ⟨?_, ?_⟩
  · refine List.Nodup.map (fun v w h => ?_) List.nodup_range
    have := congrArg Prod.fst h
    simpa using this
  · rw [RowRecordedTravelAux.sum_zipWith_range _ (N / b) (fun v : ℕ => ((v : ℤ), k (v * b)))
      (0, 0)]
    generalize hVdef : (|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) = V at hvar
    have hV0 : (0 : ℤ) ≤ V := by
      rw [← hVdef]
      exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hw : ∀ D : ℕ, D * b ≤ N →
        (∑ v ∈ Finset.range D, (if v = 0 then |k 0| else |k (v * b) - k ((v - 1) * b)|)) ≤ V := by
      intro D hD
      rcases D with _ | m
      · simpa using hV0
      · refine (RowRecordedTravelAux.sum_block_le b k m).trans ?_
        rw [← hVdef]
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => |k i - k (i - 1)|) (Finset.Ico_subset_Ico_right ?_)
          fun i _ _ => abs_nonneg _)
        have : (m + 1) * b = m * b + b := by ring
        omega
    have key : ∀ S : ℤ, S ≤ ((N / b : ℕ) : ℤ) + V →
        ((S : ℤ) : ℝ) ≤ ((N / b : ℕ) : ℝ) + δ * N := by
      intro S hS
      have h1 : ((S : ℤ) : ℝ) ≤ (((N / b : ℕ) : ℤ) : ℝ) + (V : ℝ) := by exact_mod_cast hS
      simp only [Int.cast_natCast] at h1
      linarith
    refine key _ ?_
    calc _ ≤ ∑ v ∈ Finset.range (N / b),
          ((1 : ℤ) + (if v = 0 then |k 0| else |k (v * b) - k ((v - 1) * b)|)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : v = 0
          · subst hv
            simp
          · have h1 : (((v - 1 : ℕ) : ℤ)) = (v : ℤ) - 1 := by omega
            simp [hv, h1]
      _ = ((N / b : ℕ) : ℤ) + ∑ v ∈ Finset.range (N / b),
          (if v = 0 then |k 0| else |k (v * b) - k ((v - 1) * b)|) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ((N / b : ℕ) : ℤ) + V := add_le_add le_rfl (hw _ hDb)

end AhlbergHoffman.Strict.Improvement
