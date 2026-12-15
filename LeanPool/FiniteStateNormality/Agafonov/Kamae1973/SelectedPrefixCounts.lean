/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounting
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BinaryOneSiteMass

/-!
# Selected-prefix counting bridges

Counts of range-indicator ones agree with one-letter sliding counts.  For a
strictly increasing selector, the selected letters whose physical positions lie
below an arbitrary cutoff are exactly the initial selected prefix of that
cardinality.  These are the counting identities used in the proof of Kamae
(1973), Theorem 3, pp. 139–140.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- Counting a Boolean predicate on `List.range` agrees with the cardinality of
the corresponding filtered `Finset.range`.  This is the finite counting bridge
used in Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

/-- A one-letter sliding count is the number of starts carrying that letter.
This is the singleton specialization used in the selected-prefix count of
Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem wordCount_singleton_eq_card_filter
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a : C) (N : ℕ) :
    wordCount x [a] N =
      ((Finset.range N).filter fun i => x i = a).card := by
  classical
  unfold wordCount
  let p : ℕ → Bool := fun i =>
    decide (prefixList (fun j => x (i + j)) [a].length = [a])
  change (List.range N).countP p =
    ((Finset.range N).filter fun i => x i = a).card
  rw [← card_filter_range_eq_countP p N]
  apply congrArg Finset.card
  ext i
  simp [p, prefixList]

/-- The compiled range count is the one-letter sliding count of `true` in the
range-indicator sequence.  This is the count identity used in Kamae (1973),
Theorem 3, pp. 139–140. -/
theorem rangeOneCount_eq_wordCount (τ : ℕ → ℕ) (N : ℕ) :
    rangeOneCount τ N = wordCount (rangeIndicator τ) [true] N := by
  simpa [rangeOneCount] using
    (wordCount_singleton_eq_card_filter
      (rangeIndicator τ) true N).symm

/-- Dividing the range count by the cutoff gives the one-site empirical mass of
`true`.  This is the density identity used in Kamae (1973), Theorem 3,
pp. 139–140. -/
theorem rangeOneCount_ratio_eq_empiricalLaw
    (τ : ℕ → ℕ) (N : ℕ) :
    (rangeOneCount τ N : ℝ) / (N : ℝ) =
      empiricalLaw (rangeIndicator τ) N 1 boolTrueWord := by
  have hword : List.ofFn boolTrueWord = [true] := by
    simp [boolTrueWord]
  unfold empiricalLaw
  rw [hword, ← rangeOneCount_eq_wordCount]

/-- The range count is monotone in its physical cutoff.  This is the elementary
order fact used to identify arbitrary selected prefixes in Kamae (1973),
Theorem 3, pp. 139–140. -/
private theorem rangeOneCount_mono (τ : ℕ → ℕ) :
    Monotone (rangeOneCount τ) := by
  intro M N hMN
  classical
  unfold rangeOneCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 hMN, hk.2⟩

/-- Extending a cutoff by one adds its endpoint exactly when the endpoint lies
in the selector range.  This is the local count increment behind the arbitrary
cutoff bridge of Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem rangeOneCount_succ_eq_private (τ : ℕ → ℕ) (N : ℕ) :
    rangeOneCount τ (N + 1) =
      rangeOneCount τ N +
        (if rangeIndicator τ N = true then 1 else 0) := by
  classical
  unfold rangeOneCount
  rw [Finset.range_add_one]
  by_cases h : rangeIndicator τ N = true <;>
    simp [h, Finset.filter_insert]

/-- Counting through the image point `τ j` gives exactly `j+1` selected
positions.  This is the successor-cutoff form used in the proof of Kamae
(1973), Theorem 3, pp. 139–140. -/
private theorem rangeOneCount_succ_at_image_private
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ) :
    rangeOneCount τ (τ j + 1) = j + 1 := by
  have hhit : rangeIndicator τ (τ j) = true :=
    (rangeIndicator_eq_true_iff τ (τ j)).2 ⟨j, rfl⟩
  calc
    rangeOneCount τ (τ j + 1) = rangeOneCount τ (τ j) + 1 := by
      rw [rangeOneCount_succ_eq_private τ (τ j), ite_eq_left hhit]
    _ = j + 1 := by
      rw [rangeIndicator_count_below hτ j]

/-- An output index lies below the selected-prefix length at cutoff `N` exactly
when its selected physical position lies below `N`.  This is the order bridge
in Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem index_lt_rangeOneCount_iff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j N : ℕ) :
    j < rangeOneCount τ N ↔ τ j < N := by
  constructor
  · intro hj
    by_contra hnot
    have hNle : N ≤ τ j := Nat.le_of_not_gt hnot
    have hcount : rangeOneCount τ N ≤ rangeOneCount τ (τ j) :=
      rangeOneCount_mono τ hNle
    rw [rangeIndicator_count_below hτ j] at hcount
    omega
  · intro hj
    have hle : τ j + 1 ≤ N := Nat.succ_le_of_lt hj
    have hcount : rangeOneCount τ (τ j + 1) ≤ rangeOneCount τ N :=
      rangeOneCount_mono τ hle
    rw [rangeOneCount_succ_at_image_private τ hτ j] at hcount
    omega

/-- At an arbitrary physical cutoff, counting the letter `a` in the initial
selected prefix equals counting the physical one-site pair `(a,true)`.  This is
paper lemma 22's exact counting component in Kamae (1973), Theorem 3,
pp. 139–140. -/
theorem selected_letter_count_eq_pair_wordCount {b : ℕ}
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (x : ℕ → Fin b) (a : Fin b) (N : ℕ) :
    wordCount (fun n => x (τ n)) [a] (rangeOneCount τ N) =
      wordCount (fun k => (x k, rangeIndicator τ k)) [(a, true)] N := by
  classical
  simp only [wordCount_singleton_eq_card_filter]
  change
    ((Finset.range (rangeOneCount τ N)).filter
      (fun j => x (τ j) = a)).card =
      ((Finset.range N).filter
        (fun k => (x k, rangeIndicator τ k) = (a, true))).card
  have hset :
      ((Finset.range (rangeOneCount τ N)).filter
        (fun j => x (τ j) = a)).image τ =
        (Finset.range N).filter
          (fun k => (x k, rangeIndicator τ k) = (a, true)) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨hj, hletter⟩, rfl⟩
      refine ⟨(index_lt_rangeOneCount_iff τ hτ j N).1 hj, ?_⟩
      apply Prod.ext
      · exact hletter
      · exact
          (rangeIndicator_eq_true_iff τ (τ j)).2 ⟨j, rfl⟩
    · rintro ⟨hk, hpair⟩
      have hletter : x k = a := congrArg Prod.fst hpair
      have hselected : rangeIndicator τ k = true :=
        congrArg Prod.snd hpair
      rcases (rangeIndicator_eq_true_iff τ k).1 hselected with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      exact
        ⟨(index_lt_rangeOneCount_iff τ hτ j N).2 hk,
          hletter⟩
  calc
    ((Finset.range (rangeOneCount τ N)).filter
      (fun j => x (τ j) = a)).card =
        (((Finset.range (rangeOneCount τ N)).filter
          (fun j => x (τ j) = a)).image τ).card := by
      symm
      exact Finset.card_image_of_injective _ hτ.injective
    _ = ((Finset.range N).filter
          (fun k => (x k, rangeIndicator τ k) = (a, true))).card := by
      rw [hset]

end

end Agafonov.Kamae1973
