/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence

/-!
# Niven Source Conventions
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Dropping the first a symbols of a prefix of length a+k gives the following k symbols. -/
theorem drop_prefixList_add {b : ℕ} (x : ℕ → Fin b) (a k : ℕ) :
    (prefixList x (a + k)).drop a = prefixList (fun j => x (a + j)) k := by
  rw [prefix_add, List.drop_append]
  have hd : (prefixList x a).drop a = [] := by
    simpa only [prefix_length] using (show (prefixList x a).drop (prefixList x a).length =
      [] from List.drop_length)
  simp only [hd, prefix_length, Nat.sub_self, List.drop_zero, List.nil_append]

/-- The source's suffix test at an endpoint is the corresponding start-window test. -/
theorem suffix_prefix_iff_window {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (a : ℕ) :
    w <:+ prefixList x (a + w.length) ↔ prefixList (fun j => x (a + j)) w.length = w := by
  rw [List.suffix_iff_eq_drop]
  simp only [prefix_length, Nat.add_sub_cancel_right, drop_prefixList_add]
  exact eq_comm

/-- Section 1's blocking count: suffix tests at the endpoints k,2k,...,nk. -/
noncomputable def endingBlockCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) : ℕ := by
  classical
  exact ∑ q ∈ Finset.range n, if w <:+ prefixList x ((q + 1) * w.length) then 1 else 0

/-- No offset or endpoint is lost when converting the source's aligned suffix count. -/
theorem endingBlockCount_eq_stepBlockCount {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (n : ℕ) :
    endingBlockCount x w n = stepBlockCount x w w.length 0 n := by
  classical
  unfold endingBlockCount stepBlockCount
  apply Finset.sum_congr rfl
  intro q hq
  have he : (q + 1) * w.length = q * w.length + w.length := by simp [Nat.add_mul]
  simp only [he, suffix_prefix_iff_window, blockIndicator, Nat.zero_add]
  simp

/-- Literal endpoint/suffix form of the nonuniform blocking equivalence. -/
theorem isWeightedNormal_iff_endingBlockFrequency {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ ∀ w : List (Fin b), 0 < w.length →
      Tendsto (fun n : ℕ => (endingBlockCount x w n : ℝ) / n) atTop (𝓝 (α.wordMass w)) := by
  simp only [endingBlockCount_eq_stepBlockCount]
  exact isWeightedNormal_iff_blocking α x

/-- The source's exact suffix-at-kq notation for Schnorr–Stimm equation (4.7),
with one threshold for all length-k words. -/
theorem IsNormal.schnorrStimm_equation_4_7_suffix {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : Fin k → Fin b,
      |(endingBlockCount x (List.ofFn w) n : ℝ) / n - ((b : ℝ) ^ k)⁻¹| < ε := by
  simpa only [endingBlockCount_eq_stepBlockCount, List.length_ofFn] using
    hx.schnorrStimm_equation_4_7 hb k hk ε hε


/-- Section 1's sliding count: suffix tests at endpoints 1,...,n. -/
noncomputable def endingSlidingCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) : ℕ := by
  classical
  exact ∑ q ∈ Finset.range n, if w <:+ prefixList x (q + 1) then 1 else 0

/-- Endpoint sliding and contained-start sliding agree exactly, including the empty word. -/
theorem endingSlidingCount_eq_containedBlockCount {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (n : ℕ) :
    endingSlidingCount x w n = containedBlockCount x w n := by
  classical
  by_cases hw : 0 < w.length
  · have hshort (q : ℕ) (hq : q < w.length - 1) : ¬ w <:+ prefixList x (q + 1) := by
      intro h
      have hl := h.length_le
      simp only [prefix_length] at hl
      omega
    by_cases hn : w.length - 1 ≤ n
    · have he : n = (w.length - 1) + (n - (w.length - 1)) := by omega
      unfold endingSlidingCount containedBlockCount
      calc
        _ = (∑ q ∈ Finset.range (w.length - 1), if w <:+ prefixList x (q + 1) then 1 else 0) +
            ∑ q ∈ Finset.range (n - (w.length - 1)),
              if w <:+ prefixList x ((w.length - 1 + q) + 1) then 1 else 0 := by
                nth_rw 1 [he]
                rw [Finset.sum_range_add]
        _ = 0 + blockCount x w (n - (w.length - 1)) := by
          congr 1
          · apply Finset.sum_eq_zero
            intro q hq
            simp only [hshort q (Finset.mem_range.mp hq), ↓reduceIte]
          · rw [blockCount_eq_sum]
            apply Finset.sum_congr rfl
            intro q hq
            have hqk : (w.length - 1 + q) + 1 = q + w.length := by omega
            simp only [hqk, suffix_prefix_iff_window, blockIndicator]
            simp
        _ = _ := zero_add _
    · unfold endingSlidingCount containedBlockCount
      have hzero : n - (w.length - 1) = 0 := by omega
      rw [hzero]
      simp only [blockCount, List.range_zero, List.countP_nil]
      apply Finset.sum_eq_zero
      intro q hq
      have hq' : q < w.length - 1 := by have := Finset.mem_range.mp hq; omega
      simp only [hshort q hq', ↓reduceIte]
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [endingSlidingCount, containedBlockCount]

/-- The repository's definition exactly matches Section 1's endpoint sliding limits. -/
theorem isWeightedNormal_iff_endingSlidingFrequency {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ ∀ w : List (Fin b),
      Tendsto (fun n : ℕ => (endingSlidingCount x w n : ℝ) / n) atTop (𝓝 (α.wordMass w)) := by
  simp only [endingSlidingCount_eq_containedBlockCount]
  exact isWeightedNormal_iff_contained α x

/-- Theorem 1.1 in the source's literal endpoint/suffix notation. -/
theorem weighted_niven_suffix_equivalence {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    (∀ w : List (Fin b), Tendsto (fun n : ℕ => (endingSlidingCount x w n : ℝ) / n)
      atTop (𝓝 (α.wordMass w))) ↔
    (∀ w : List (Fin b), 0 < w.length →
      Tendsto (fun n : ℕ => (endingBlockCount x w n : ℝ) / n) atTop (𝓝 (α.wordMass w))) := by
  rw [← isWeightedNormal_iff_endingSlidingFrequency, isWeightedNormal_iff_endingBlockFrequency]


/-- A residue count with the Section 7 convention: every word lies wholly in the prefix. -/
def containedResidueCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (s n : ℕ) : ℕ :=
  residueBlockCount x w s (n - (w.length - 1))

/-- The finite-word residue count is exactly this contained-prefix count. -/
theorem finiteResidueCount_prefix_eq {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (hw : 0 < w.length) (s n : ℕ) :
    finiteResidueCount w (prefixList x n) s = containedResidueCount x w s n := by
  simp only [finiteResidueCount, prefix_length, containedResidueCount, residueBlockCount]
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteBlockIndicator_prefix x w n j (by have := Finset.mem_range.mp hj; omega)]

/-- The contained and uncontained residue conventions differ by at most k−1 starts. -/
theorem residueBlockCount_contained_bound {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (s n : ℕ) :
    |(residueBlockCount x w s n : ℝ) - containedResidueCount x w s n| ≤ (w.length - 1 : ℕ) := by
  obtain ⟨hl, hu⟩ := residueBlockCount_gap x w s (n - (w.length - 1)) n (Nat.sub_le _ _)
  have hu' : residueBlockCount x w s n ≤
      residueBlockCount x w s (n - (w.length - 1)) + (w.length - 1) := by omega
  have hlR : (containedResidueCount x w s n : ℝ) ≤ residueBlockCount x w s n := by exact_mod_cast hl
  have huR : (residueBlockCount x w s n : ℝ) ≤ containedResidueCount x w s n + (w.length -
    1 : ℕ) := by exact_mod_cast hu'
  rw [abs_of_nonneg (sub_nonneg.mpr hlR)]
  linarith

/-- Borel normality in the literal wholly-contained residue convention of Section 7. -/
theorem isWeightedBorelNormal_iff_finiteResidueFrequency {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedBorelNormal α x ↔ ∀ w : List (Fin b), 0 < w.length →
      ∀ s : ℕ, s < w.length → Tendsto
        (fun n : ℕ => (finiteResidueCount w (prefixList x n) s : ℝ) / n)
        atTop (𝓝 (α.wordMass w / w.length)) := by
  unfold IsWeightedBorelNormal
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  simp only [finiteResidueCount_prefix_eq x w hw]
  exact frequency_tendsto_iff_bounded_difference _ _ _ _ (residueBlockCount_contained_bound x w s)

/-- Theorem 7.11's exact contained-prefix residue statement, without a boundary convention
  shortcut. -/
theorem isWeightedNormal_iff_sourceBorel {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ ∀ w : List (Fin b), 0 < w.length →
      ∀ s : ℕ, s < w.length → Tendsto
        (fun n : ℕ => (finiteResidueCount w (prefixList x n) s : ℝ) / n)
        atTop (𝓝 (α.wordMass w / w.length)) := by
  rw [isWeightedNormal_iff_borel, isWeightedBorelNormal_iff_finiteResidueFrequency]

end Agafonov
