/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence

/-!
# Prefix marginals of a finite block law

An arbitrary probability law on words of one fixed length induces prefix
masses. These masses are normalized, split over the next letter, and retain
positivity and rationality. No independence assumption is imposed on the law.
-/

@[expose] public section


namespace Agafonov.LetterDistribution
open scoped BigOperators
noncomputable section

variable {b k : ℕ}

open Classical in
/-- The probability that a word drawn from `β` begins with `u`. -/
def blockPrefixMass (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (u : List (Fin b)) : ℝ :=
  ∑ w : Fin k → Fin b,
    if u <+: List.ofFn w then β.prob ((blockWordEquiv b k).symm w) else 0

open Classical in
@[simp] theorem blockPrefixMass_nil
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) :
    β.blockPrefixMass (b := b) (k := k) [] = 1 := by
  simp only [blockPrefixMass, List.nil_prefix, ite_true]
  rw [(blockWordEquiv b k).symm.sum_comp β.prob]
  exact β.sum_eq_one

open Classical in
theorem blockPrefixMass_nonneg
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) (u : List (Fin b)) :
    0 ≤ β.blockPrefixMass (k := k) u := by
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact β.nonneg _
  · exact le_rfl

open Classical in
/-- At the full block length the marginal is the specified block probability. -/
@[simp] theorem blockPrefixMass_ofFn
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) (v : Fin k → Fin b) :
    β.blockPrefixMass (List.ofFn v) = β.prob ((blockWordEquiv b k).symm v) := by
  have hp (w : Fin k → Fin b) : List.ofFn v <+: List.ofFn w ↔ v = w := by
    constructor
    · intro h
      exact List.ofFn_injective (h.eq_of_length (by simp))
    · intro h
      simp [h]
  simp [blockPrefixMass, hp]

open Classical in
private theorem sum_next_prefix_indicator (u v : List (Fin b))
    (huv : u.length < v.length) (c : ℝ) :
    (∑ a : Fin b, if u ++ [a] <+: v then c else 0) =
      if u <+: v then c else 0 := by
  by_cases h : u <+: v
  · obtain ⟨z, rfl⟩ := h
    cases z with
    | nil => simp at huv
    | cons a z => simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    apply ite_eq_right
    intro ha
    exact h ((List.prefix_append u [a]).trans ha)

open Classical in
/-- The mass of a proper prefix is the sum of its one-letter extensions. -/
theorem sum_blockPrefixMass_append
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (u : List (Fin b)) (hu : u.length < k) :
    (∑ a : Fin b, β.blockPrefixMass (k := k) (u ++ [a])) =
      β.blockPrefixMass (k := k) u := by
  unfold blockPrefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  exact sum_next_prefix_indicator u (List.ofFn w) (by simpa using hu) _

open Classical in
/-- Every feasible prefix has positive marginal under a full-support law. -/
theorem blockPrefixMass_pos
    (β : LetterDistribution (Fintype.card (Fin k → Fin b))) (hβ : β.FullSupport)
    (hb : 0 < b) (u : List (Fin b)) (hu : u.length ≤ k) :
    0 < β.blockPrefixMass (k := k) u := by
  let w : Fin k → Fin b := fun i =>
    if h : i.val < u.length then u[i.val] else ⟨0, hb⟩
  have hp : u <+: List.ofFn w := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simpa using hu, ?_⟩
    intro i hi
    simp [w, hi]
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin k → Fin b)))
    (f := fun v => if u <+: List.ofFn v then β.prob ((blockWordEquiv b k).symm v) else 0)
    (fun v _ => by
      split_ifs
      · exact β.nonneg _
      · exact le_rfl)
    (Finset.mem_univ w)
  have hw : 0 < (if u <+: List.ofFn w then β.prob ((blockWordEquiv b k).symm w) else 0) := by
    simpa [hp] using hβ ((blockWordEquiv b k).symm w)
  exact lt_of_lt_of_le hw hle

open Classical in
/-- Finite prefix marginals of a rational block law are rational. -/
theorem blockPrefixMass_rational
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : ∀ i, ∃ q : ℚ, (q : ℝ) = β.prob i) (u : List (Fin b)) :
    ∃ q : ℚ, (q : ℝ) = β.blockPrefixMass (k := k) u := by
  choose q hq using hβ
  refine ⟨∑ w : Fin k → Fin b, if u <+: List.ofFn w then q ((blockWordEquiv b k).symm w) else 0, ?_⟩
  simp only [Rat.cast_sum, blockPrefixMass]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [hq]

end
end Agafonov.LetterDistribution
