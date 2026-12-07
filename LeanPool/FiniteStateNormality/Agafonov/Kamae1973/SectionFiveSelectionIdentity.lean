/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveIndicatorAlgebra

/-!
# Selection identities for binary indicators

The pointwise intersection of a binary sequence with a selector indicator is
the result of writing the selected subsequence along that indicator. When the
selected subsequence has infinite support, its support enumerator gives the
corresponding composite selector. These are the two forms of the selection
identity in Kamae (1973), Section 5, pp. 147–148, equation (5.1).
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- The rank of the selector indicator at the image of its index is that
index. This is the counting identity of Kamae (1973), Lemma 4.1, p. 141. -/
private theorem rangeIndicator_oneRank_at
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k : ℕ) :
    oneRank (rangeIndicator τ) (τ k) = k := by
  simpa [oneRank, rangeOneCount] using rangeIndicator_count_below hτ k

/-- Intersecting a binary sequence with a selector indicator is writing its
selected subsequence along that indicator. This is the first selection
identity in Kamae (1973), equation (5.1), p. 147. -/
theorem pointwiseAnd_rangeIndicator_eq_writeAlong
    (α : ℕ → Bool) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    pointwiseAnd α (rangeIndicator τ) =
      writeAlong (rangeIndicator τ) (α ∘ τ) := by
  classical
  funext i
  by_cases hi : i ∈ Set.range τ
  · rcases hi with ⟨k, rfl⟩
    have hrank : oneRank (rangeIndicator τ) (τ k) = k :=
      rangeIndicator_oneRank_at τ hτ k
    have hmem : rangeIndicator τ (τ k) = true := by
      simp [rangeIndicator]
    simp [pointwiseAnd, writeAlong, hrank, hmem]
  · have hmem : rangeIndicator τ i = false := by
      simp [rangeIndicator, hi]
    simp [pointwiseAnd, writeAlong, hmem]

/-- If the selected subsequence has infinitely many ones, the composite of
the selector with its support enumerator has indicator equal to the
intersection of the original sequence and the selector indicator. This is
the support-enumerator form of Kamae (1973), equation (5.1), p. 147. -/
theorem rangeIndicator_comp_kthOne_eq_pointwiseAnd
    (α : ℕ → Bool) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hselected : HasInfiniteOnes (α ∘ τ)) :
    rangeIndicator (τ ∘ kthOne (α ∘ τ)) =
      pointwiseAnd α (rangeIndicator τ) := by
  have hselectedMono : StrictMono (kthOne (α ∘ τ)) :=
    kthOne_strictMono (α ∘ τ) hselected
  have hcomp :=
    rangeIndicator_comp_eq_writeAlong τ (kthOne (α ∘ τ)) hτ hselectedMono
  rw [rangeIndicator_kthOne (α ∘ τ) hselected] at hcomp
  calc
    rangeIndicator (τ ∘ kthOne (α ∘ τ)) =
        writeAlong (rangeIndicator τ) (α ∘ τ) := hcomp
    _ = pointwiseAnd α (rangeIndicator τ) :=
      (pointwiseAnd_rangeIndicator_eq_writeAlong α τ hτ).symm


end Agafonov.Kamae1973
