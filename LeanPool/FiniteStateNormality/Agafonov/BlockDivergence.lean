/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSupport
public import LeanPool.FiniteStateNormality.Agafonov.NivenSourceConventions

/-!
# Block Divergence
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

open Classical in
/-- Indexing fixed-length words only to reuse the existing finite KL definition. -/
abbrev blockWordEquiv (b k : ℕ) := (Fintype.equivFin (Fin k → Fin b)).symm

open Classical in
/-- Law of a block of independent letters under the given letter distribution. -/
def LetterDistribution.blockLaw {b : ℕ} (α : LetterDistribution b) (k : ℕ) :
    LetterDistribution (Fintype.card (Fin k → Fin b)) where
  prob i := α.wordMass (List.ofFn (blockWordEquiv b k i))
  nonneg i := α.wordMass_nonneg _
  sum_eq_one := by
    rw [(blockWordEquiv b k).sum_comp (fun w => α.wordMass (List.ofFn w))]
    exact α.sum_wordMass k

open Classical in
/-- Actual aligned empirical law after n+1 complete blocks, with no empty-prefix convention. -/
def empiricalBlockLaw {b : ℕ} (x : ℕ → Fin b) (k n : ℕ) :
    LetterDistribution (Fintype.card (Fin k → Fin b)) where
  prob i := (stepBlockCount x (List.ofFn (blockWordEquiv b k i)) k 0 (n+1) : ℝ) / (n+1)
  nonneg i := by positivity
  sum_eq_one := by
    rw [(blockWordEquiv b k).sum_comp (fun w =>
      (stepBlockCount x (List.ofFn w) k 0 (n+1) : ℝ) / (n+1)), ← Finset.sum_div]
    have h := sampledWindowSum_eq_counts x k 0 k (n+1) (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [← h]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simpa only [Nat.cast_add, Nat.cast_one] using div_self hn

open Classical in
/-- Kullback–Leibler divergence of empirical aligned blocks from the product block law. -/
def blockKL {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b) (k n : ℕ) : ℝ≥0∞ :=
  (empiricalBlockLaw x k n).klBits (α.blockLaw k)

open Classical in
/-- The finite branch is exactly the source sum on actual word counts;
the finite enumeration has no mathematical effect on its value. -/
theorem blockKL_finite_value {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b)
    (k n : ℕ) (hfin : blockKL x α k n ≠ ∞) :
    (blockKL x α k n).toReal =
      (∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n+1) : ℝ) / (n+1)) *
          Real.log (((stepBlockCount x (List.ofFn w) k 0 (n+1) : ℝ) / (n+1)) /
            α.wordMass (List.ofFn w))) / Real.log 2 := by
  rw [blockKL, LetterDistribution.klBits_finite_value _ _ hfin]
  congr 1
  exact (blockWordEquiv b k).sum_comp (fun w =>
    ((stepBlockCount x (List.ofFn w) k 0 (n+1) : ℝ) / (n+1)) *
      Real.log (((stepBlockCount x (List.ofFn w) k 0 (n+1) : ℝ) / (n+1)) /
        α.wordMass (List.ofFn w)))

open Classical in
/-- The empirical vector is the paper's literal endpoint count on each word. -/
theorem empiricalBlockLaw_eq_endingCount {b : ℕ} (x : ℕ → Fin b) (k n : ℕ)
    (w : Fin k → Fin b) :
    (empiricalBlockLaw x k n).prob ((blockWordEquiv b k).symm w) =
      (endingBlockCount x (List.ofFn w) (n+1) : ℝ) / (n+1) := by
  simp [empiricalBlockLaw, endingBlockCount_eq_stepBlockCount]

open Classical in
theorem blockKL_eq_top_of_word {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b)
    (k n : ℕ) (w : Fin k → Fin b)
    (hc : 0 < stepBlockCount x (List.ofFn w) k 0 (n + 1))
    (hz : α.wordMass (List.ofFn w) = 0) : blockKL x α k n = ∞ := by
  apply LetterDistribution.klBits_of_zero _ _ ((blockWordEquiv b k).symm w)
  · simp only [empiricalBlockLaw, Equiv.apply_symm_apply]
    exact div_pos (by exact_mod_cast hc) (by positivity)
  · simpa [LetterDistribution.blockLaw] using hz

open Classical in
/-- An unsupported first letter leaves positive empirical mass outside the
reference support at every positive aligned-block prefix, at every length. -/
theorem blockKL_top_of_initial_zero {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b)
    (hz : α.prob (x 0) = 0) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    blockKL x α k n = ∞ := by
  let w : Fin k → Fin b := fun i => x i
  apply blockKL_eq_top_of_word x α k n w
  · have hi : blockIndicator x (List.ofFn w) 0 = 1 := by
      simp [blockIndicator, prefixList, w]
    have hle := Finset.single_le_sum
      (f := fun j => blockIndicator x (List.ofFn w) (0+j*k))
      (s := Finset.range (n+1)) (fun j _ => Nat.zero_le _) (show 0 ∈ Finset.range (n+1) by simp)
    simpa [stepBlockCount, hi] using (lt_of_lt_of_le (by simp [hi]) hle : 0 < _)
  · rw [LetterDistribution.wordMass_ofFn]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) hz

open Classical in
/-- Source lower block divergence: limit inferior over positive complete-block counts. -/
def lowerBlockDivergence {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ) : ℝ≥0∞ :=
  liminf (blockKL x α k) atTop

open Classical in
/-- Source upper block divergence: limit superior over positive complete-block counts. -/
def upperBlockDivergence {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ) : ℝ≥0∞ :=
  limsup (blockKL x α k) atTop

open Classical in
/-- ADSD Section II lower divergence: supremum of normalized positive block divergences. -/
def lowerDivergence {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b) : ℝ≥0∞ :=
  ⨆ k : ℕ, lowerBlockDivergence x α (k+1) / (k+1 : ℕ)

open Classical in
/-- ADSD Section II upper divergence: supremum of normalized positive block divergences. -/
def upperDivergence {b : ℕ} (x : ℕ → Fin b) (α : LetterDistribution b) : ℝ≥0∞ :=
  ⨆ k : ℕ, upperBlockDivergence x α (k+1) / (k+1 : ℕ)

open Classical in
theorem lowerBlockDivergence_top_of_initial_zero {b : ℕ} (x : ℕ → Fin b)
    (α : LetterDistribution b) (hz : α.prob (x 0) = 0) (k : ℕ) (hk : 0 < k) :
    lowerBlockDivergence x α k = ∞ := by
  have he : blockKL x α k = fun _ => ∞ := funext (blockKL_top_of_initial_zero x α hz k hk)
  simp [lowerBlockDivergence, he]

open Classical in
theorem upperBlockDivergence_top_of_initial_zero {b : ℕ} (x : ℕ → Fin b)
    (α : LetterDistribution b) (hz : α.prob (x 0) = 0) (k : ℕ) (hk : 0 < k) :
    upperBlockDivergence x α k = ∞ := by
  have he : blockKL x α k = fun _ => ∞ := funext (blockKL_top_of_initial_zero x α hz k hk)
  simp [upperBlockDivergence, he]

open Classical in
theorem lowerDivergence_top_of_initial_zero {b : ℕ} (x : ℕ → Fin b)
    (α : LetterDistribution b) (hz : α.prob (x 0) = 0) :
    lowerDivergence x α = ∞ := by
  apply top_unique
  have h := le_iSup (fun k : ℕ => lowerBlockDivergence x α (k+1) / (k+1 : ℕ)) 0
  simpa [lowerDivergence, lowerBlockDivergence_top_of_initial_zero x α hz 1 (by decide)] using h

open Classical in
theorem upperDivergence_top_of_initial_zero {b : ℕ} (x : ℕ → Fin b)
    (α : LetterDistribution b) (hz : α.prob (x 0) = 0) :
    upperDivergence x α = ∞ := by
  apply top_unique
  have h := le_iSup (fun k : ℕ => upperBlockDivergence x α (k+1) / (k+1 : ℕ)) 0
  simpa [upperDivergence, upperBlockDivergence_top_of_initial_zero x α hz 1 (by decide)] using h

open Classical in
theorem LetterDistribution.blockLaw_fullSupport {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (k : ℕ) : (α.blockLaw k).FullSupport := by
  intro i
  exact α.wordMass_pos hα _

open Classical in
theorem blockKL_ne_top_of_fullSupport {b : ℕ} (x : ℕ → Fin b)
    (α : LetterDistribution b) (hα : α.FullSupport) (k n : ℕ) :
    blockKL x α k n ≠ ∞ := by
  rw [blockKL, LetterDistribution.klBits_of_fullSupport_right _ _ (α.blockLaw_fullSupport hα k)]
  exact ENNReal.ofReal_ne_top

end
end Agafonov
