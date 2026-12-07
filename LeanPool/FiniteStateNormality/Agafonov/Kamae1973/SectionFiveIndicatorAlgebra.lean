/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveSupportEnumerator
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounting

/-!
# Section Five Indicator Algebra
-/

@[expose] public section

namespace Agafonov.Kamae1973

/-- The prefix rank of a selector's range indicator at its image is its index.
This is the counting identity of Kamae (1973), Lemma 4.1, p. 141. -/
private theorem oneRank_rangeIndicator_at
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k : ℕ) :
    oneRank (rangeIndicator τ) (τ k) = k := by
  simpa [oneRank, rangeOneCount] using rangeIndicator_count_below hτ k

/-- The range indicator of a strictly increasing selector has that selector as
its support enumerator, by the rank count in Kamae (1973), Lemma 4.1, p. 141. -/
theorem kthOne_rangeIndicator
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    kthOne (rangeIndicator τ) = τ := by
  classical
  funext k
  change Nat.nth (fun i => rangeIndicator τ i = true) k = τ k
  have hcard : oneRank (rangeIndicator τ) (τ k) = k :=
    oneRank_rangeIndicator_at τ hτ k
  have hcount :
      Nat.count (fun i => rangeIndicator τ i = true) (τ k) = k := by
    rw [Nat.count_eq_card_filter_range]
    exact hcard
  have hmem : rangeIndicator τ (τ k) = true := by
    simp [rangeIndicator]
  have hnth := Nat.nth_count (p := fun i => rangeIndicator τ i = true) hmem
  rw [hcount] at hnth
  exact hnth

/-- At a point in the range of the outer selector, membership in the composite
range is exactly membership of its index in the inner range (Kamae (1973),
equation (5.1), p. 147). -/
private theorem rangeIndicator_comp_at
    (σ τ : ℕ → ℕ) (hσ : StrictMono σ) (k : ℕ) :
    rangeIndicator (σ ∘ τ) (σ k) = rangeIndicator τ k := by
  classical
  by_cases h : k ∈ Set.range τ
  · rcases h with ⟨j, hj⟩
    subst k
    simp [rangeIndicator]
  · have hnot : σ k ∉ Set.range (σ ∘ τ) := by
      rintro ⟨j, hj⟩
      exact h ⟨j, hσ.injective (by simpa [Function.comp_apply] using hj)⟩
    simp [rangeIndicator, h, hnot]

/-- The range indicator of a composite selector is the writing operation in
Kamae (1973), equation (5.1), p. 147. -/
theorem rangeIndicator_comp_eq_writeAlong
    (σ τ : ℕ → ℕ) (hσ : StrictMono σ) (_hτ : StrictMono τ) :
    rangeIndicator (σ ∘ τ) =
      writeAlong (rangeIndicator σ) (rangeIndicator τ) := by
  classical
  funext i
  by_cases hi : i ∈ Set.range σ
  · rcases hi with ⟨k, rfl⟩
    rw [rangeIndicator_comp_at σ τ hσ k]
    have hrank : oneRank (rangeIndicator σ) (σ k) = k :=
      oneRank_rangeIndicator_at σ hσ k
    simp [writeAlong, hrank, rangeIndicator]
  · have hcomp : i ∉ Set.range (σ ∘ τ) := by
      rintro ⟨k, hk⟩
      exact hi ⟨τ k, by simpa [Function.comp_apply] using hk⟩
    simp [writeAlong, rangeIndicator, hi, hcomp]

/-- Restricting the composite range indicator to the outer selector recovers
the inner range indicator, the second identity in Kamae (1973), equation (5.1),
p. 147. -/
theorem rangeIndicator_comp_restrict_eq
    (σ τ : ℕ → ℕ) (hσ : StrictMono σ) (_hτ : StrictMono τ) :
    restrictAlong (rangeIndicator (σ ∘ τ)) (rangeIndicator σ) =
      rangeIndicator τ := by
  funext k
  change rangeIndicator (σ ∘ τ) (kthOne (rangeIndicator σ) k) =
    rangeIndicator τ k
  rw [kthOne_rangeIndicator σ hσ]
  exact rangeIndicator_comp_at σ τ hσ k

/-- Writing a payload along an infinite mask and restricting back recovers the
payload, as in Kamae (1973), Lemma 5.2, p. 147. -/
theorem writeAlong_restrictAlong
    (α β : ℕ → Bool) (hβ : HasInfiniteOnes β) :
    restrictAlong (writeAlong β α) β = α := by
  funext k
  simp [restrictAlong, writeAlong, kthOne_mem β hβ k,
    oneRank_kthOne β hβ k]

end Agafonov.Kamae1973
