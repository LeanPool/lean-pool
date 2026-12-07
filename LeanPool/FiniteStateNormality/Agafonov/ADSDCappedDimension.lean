/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension

/-!
# Capped finite-state dimensions and the baseline chain

Huang, Lutz, Mayordomo and Stull, Asymptotic Divergences and Strong
Dichotomy (IEEE TIT 2021), Section IV, p. 7, lines 1088–1092, assert
`0 ≤ dim_FS^α(S) ≤ Dim_FS^α(S) ≤ 1` for every letter distribution `α` and
every sequence `S`. The exponent sets are subsets of `[0, ∞)` and may be
empty when `α` has zero-probability letters; the raw real infimum
`finiteStateStrongDimension` then takes the value `Real.sInf ∅ = 0`, and an
uncapped extended-real infimum would take `+∞`. Either way the printed
chain is not established at that boundary (errata entry ADSD P06).

The dimensions here take the infimum of the exponent set with `1`
added, the infimum in `[0, 1]`. For these the chain holds for every `α`
and every sequence, using only that strong success implies success. When
the exponent set has an element at most `1`, the capped dimension equals
the raw one, so the existing dimension theorems transfer.
-/

@[expose] public section



namespace Agafonov

/-- Strong success exponents are success exponents. -/
theorem finiteStateStrongSuccessExponents_subset {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    finiteStateStrongSuccessExponents α x ⊆
      finiteStateSuccessExponents α x := by
  rintro s ⟨hs, Q, hQ, G, hR, hG⟩
  exact ⟨hs, Q, hQ, G, hR, hG.succeeds⟩

/-- Finite-state `α`-dimension as the infimum in `[0, 1]` of the success
exponents (Section IV, with the empty infimum equal to `1`). -/
noncomputable def finiteStateCappedDimension {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ :=
  sInf (insert 1 (finiteStateSuccessExponents α x))

/-- Finite-state strong `α`-dimension as the infimum in `[0, 1]` of the
strong success exponents. -/
noncomputable def finiteStateCappedStrongDimension {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) : ℝ :=
  sInf (insert 1 (finiteStateStrongSuccessExponents α x))

private theorem insertOne_bddBelow (E : Set ℝ) (hE : ∀ s ∈ E, 0 ≤ s) :
    BddBelow (insert 1 E) := by
  refine ⟨0, ?_⟩
  rintro y (rfl | hy)
  · norm_num
  · exact hE y hy

private theorem insertOne_sInf_nonneg (E : Set ℝ) (hE : ∀ s ∈ E, 0 ≤ s) :
    0 ≤ sInf (insert 1 E) := by
  apply Real.sInf_nonneg
  rintro y (rfl | hy)
  · norm_num
  · exact hE y hy

/-- The baseline chain of Huang–Lutz–Mayordomo–Stull, Section IV, p. 7,
lines 1088–1092, for every letter distribution and every sequence, with
the dimensions taken in `[0, 1]`.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (corrected). -/
theorem finiteStateCappedDimension_chain {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    0 ≤ finiteStateCappedDimension α x ∧
      finiteStateCappedDimension α x ≤ finiteStateCappedStrongDimension α x ∧
      finiteStateCappedStrongDimension α x ≤ 1 := by
  have hE : ∀ s ∈ finiteStateSuccessExponents α x, 0 ≤ s := fun _ hs => hs.1
  have hF : ∀ s ∈ finiteStateStrongSuccessExponents α x, 0 ≤ s :=
    fun _ hs => hs.1
  refine ⟨insertOne_sInf_nonneg _ hE, ?_, ?_⟩
  · exact csInf_le_csInf (insertOne_bddBelow _ hE)
      ⟨1, Set.mem_insert 1 _⟩
      (Set.insert_subset_insert
        (finiteStateStrongSuccessExponents_subset α x))
  · exact csInf_le (insertOne_bddBelow _ hF) (Set.mem_insert 1 _)

/-- When some success exponent is at most `1`, the capped dimension is the
raw infimum `finiteStateDimension`. -/
theorem finiteStateCappedDimension_eq_of_exists_le_one {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b)
    (h : ∃ s ∈ finiteStateSuccessExponents α x, s ≤ 1) :
    finiteStateCappedDimension α x = finiteStateDimension α x := by
  obtain ⟨s, hs, hs1⟩ := h
  unfold finiteStateCappedDimension finiteStateDimension
  have hB : BddBelow (finiteStateSuccessExponents α x) := ⟨0, fun _ ht => ht.1⟩
  rw [csInf_insert hB ⟨s, hs⟩]
  exact inf_eq_right.mpr ((csInf_le hB hs).trans hs1)

/-- When some strong success exponent is at most `1`, the capped strong
dimension is the raw infimum `finiteStateStrongDimension`. -/
theorem finiteStateCappedStrongDimension_eq_of_exists_le_one {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b)
    (h : ∃ s ∈ finiteStateStrongSuccessExponents α x, s ≤ 1) :
    finiteStateCappedStrongDimension α x =
      finiteStateStrongDimension α x := by
  obtain ⟨s, hs, hs1⟩ := h
  unfold finiteStateCappedStrongDimension finiteStateStrongDimension
  have hB : BddBelow (finiteStateStrongSuccessExponents α x) := ⟨0, fun _ ht => ht.1⟩
  rw [csInf_insert hB ⟨s, hs⟩]
  exact inf_eq_right.mpr ((csInf_le hB hs).trans hs1)


end Agafonov
