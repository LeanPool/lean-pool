/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryLastPassageSubadditivity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Airy passage summable error -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- DOV E:subadd: the centered bridge readout is controlled by the centered
Brownian readout and both signs of each error profile. -/
theorem airy_representation_passage_error {k : ℕ}
    (H R X : RowProfiles k) (xy : TimeInterval) (b r s : ℝ)
    (hR : |lastPassage R xy| ≤ r ∧ |lastPassage (-R) xy| ≤ r)
    (hX : |lastPassage X xy| ≤ s ∧ |lastPassage (-X) xy| ≤ s) :
    |lastPassage (H + R + X) xy - b| ≤ |lastPassage H xy - b| + r + s := by
  -- Apply E:subadd, retaining both negative-profile terms in the lower bound.
  obtain ⟨hlower, hupper⟩ := lastPassage_triple_add_bounds H R X xy
  have hR_upper : lastPassage R xy ≤ r := (le_abs_self _).trans hR.1
  have hnegR_upper : lastPassage (-R) xy ≤ r := (le_abs_self _).trans hR.2
  have hX_upper : lastPassage X xy ≤ s := (le_abs_self _).trans hX.1
  have hnegX_upper : lastPassage (-X) xy ≤ s := (le_abs_self _).trans hX.2
  apply abs_le.2
  constructor
  · have hbase := neg_abs_le (lastPassage H xy - b)
    linarith
  · have hbase := le_abs_self (lastPassage H xy - b)
    linarith

/-- DOV Theorem 6.3, Step 4: the optimized exponents agree at `γ = 4/21`. -/
theorem airy_passage_exponents (γ : ℝ) (hγ : γ = 4 / 21) :
    (2 / 3 : ℝ) - 5 * γ / 4 = 3 / 7 ∧
      (1 / 3 : ℝ) + γ / 2 = 3 / 7 := by
  rw [hγ]
  constructor <;> norm_num

/-- DOV Theorem 6.3, Step 4: the four kinds of exceptional event control
 the coupled readout. The five profile events distinguish both signs of the
 linear and sparse errors. Each input summability assertion is conditional. -/
theorem airy_passage_summable_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω) (xy : ℕ → TimeInterval)
    (H R X : (n : ℕ) → Ω → RowProfiles n) (A : ℕ → Ω → ℝ)
    (b a r s : ℕ → ℝ)
    (hH : (∑' n, μ n {ω | a n < |lastPassage (H n ω) (xy n) - b n|}) < ⊤)
    (hR : (∑' n, μ n {ω | r n < |lastPassage (R n ω) (xy n)|}) < ⊤)
    (hRneg : (∑' n, μ n {ω | r n < |lastPassage (-(R n ω)) (xy n)|}) < ⊤)
    (hX : (∑' n, μ n {ω | s n < |lastPassage (X n ω) (xy n)|}) < ⊤)
    (hXneg : (∑' n, μ n {ω | s n < |lastPassage (-(X n ω)) (xy n)|}) < ⊤)
    (hcouple : (∑' n, μ n {ω | A n ω ≠ lastPassage (H n ω + R n ω + X n ω) (xy n)}) < ⊤) :
    (∑' n, μ n {ω | a n + r n + s n < |A n ω - b n|}) < ⊤ := by
  -- Outside the coupling failure and the five error events, E:subadd applies.
  have hbound (n : ℕ) :
      μ n {ω | a n + r n + s n < |A n ω - b n|} ≤
        μ n {ω | a n < |lastPassage (H n ω) (xy n) - b n|} +
        μ n {ω | r n < |lastPassage (R n ω) (xy n)|} +
        μ n {ω | r n < |lastPassage (-(R n ω)) (xy n)|} +
        μ n {ω | s n < |lastPassage (X n ω) (xy n)|} +
        μ n {ω | s n < |lastPassage (-(X n ω)) (xy n)|} +
        μ n {ω | A n ω ≠ lastPassage (H n ω + R n ω + X n ω) (xy n)} := by
    let E₁ := {ω | a n < |lastPassage (H n ω) (xy n) - b n|}
    let E₂ := {ω | r n < |lastPassage (R n ω) (xy n)|}
    let E₃ := {ω | r n < |lastPassage (-(R n ω)) (xy n)|}
    let E₄ := {ω | s n < |lastPassage (X n ω) (xy n)|}
    let E₅ := {ω | s n < |lastPassage (-(X n ω)) (xy n)|}
    let E₆ := {ω | A n ω ≠ lastPassage (H n ω + R n ω + X n ω) (xy n)}
    have hsub : {ω | a n + r n + s n < |A n ω - b n|} ⊆
        ((((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆ := by
      intro ω hω
      by_contra h
      have h₁ : |lastPassage (H n ω) (xy n) - b n| ≤ a n := by
        by_contra h'; exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (lt_of_not_ge h'))))))
      have h₂ : |lastPassage (R n ω) (xy n)| ≤ r n := by
        by_contra h'; exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (lt_of_not_ge h'))))))
      have h₃ : |lastPassage (-(R n ω)) (xy n)| ≤ r n := by
        by_contra h'; exact h (Or.inl (Or.inl (Or.inl (Or.inr (lt_of_not_ge h')))))
      have h₄ : |lastPassage (X n ω) (xy n)| ≤ s n := by
        by_contra h'; exact h (Or.inl (Or.inl (Or.inr (lt_of_not_ge h'))))
      have h₅ : |lastPassage (-(X n ω)) (xy n)| ≤ s n := by
        by_contra h'; exact h (Or.inl (Or.inr (lt_of_not_ge h')))
      have h₆ : A n ω = lastPassage (H n ω + R n ω + X n ω) (xy n) := by
        by_contra h'; exact h (Or.inr h')
      have hp := airy_representation_passage_error (H n ω) (R n ω) (X n ω)
        (xy n) (b n) (r n) (s n) ⟨h₂, h₃⟩ ⟨h₄, h₅⟩
      change a n + r n + s n < |A n ω - b n| at hω
      rw [h₆] at hω
      linarith
    calc
      _ ≤ μ n (((((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∪ E₅) ∪ E₆) := MeasureTheory.measure_mono hsub
      _ ≤ _ := by
        calc
          _ ≤ μ n ((((E₁ ∪ E₂) ∪ E₃) ∪ E₄) ∪ E₅) + μ n E₆ := MeasureTheory.measure_union_le _ _
          _ ≤ (μ n (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) + μ n E₅) + μ n E₆ := by
            gcongr
            exact MeasureTheory.measure_union_le _ _
          _ ≤ ((μ n ((E₁ ∪ E₂) ∪ E₃) + μ n E₄) + μ n E₅) + μ n E₆ := by
            gcongr
            exact MeasureTheory.measure_union_le _ _
          _ ≤ (((μ n (E₁ ∪ E₂) + μ n E₃) + μ n E₄) + μ n E₅) + μ n E₆ := by
            gcongr
            exact MeasureTheory.measure_union_le _ _
          _ ≤ _ := by gcongr; exact MeasureTheory.measure_union_le _ _
  -- Sum the union bound, using the six summable inputs.
  apply lt_of_le_of_lt (tsum_le_tsum hbound)
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
    ENNReal.tsum_add, ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hH, hR⟩, hRneg⟩, hX⟩, hXneg⟩, hcouple⟩

/-- DOV Theorem 6.3, Step 4: a fixed coefficient is absorbed by one extra
logarithm for all sufficiently large ranks. -/
theorem airy_passage_log_absorption (C : ℝ) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      C * ((n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d) ≤
        (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ (d + 1) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlog.eventually (Filter.eventually_ge_atTop (max C 0)))
  refine ⟨N, fun n hn => ?_⟩
  have hnlog : max C 0 ≤ Real.log n := hN n hn
  have hC : C ≤ Real.log n := (le_max_left _ _).trans hnlog
  have hlogpos : 0 ≤ Real.log n := (le_max_right _ _).trans hnlog
  have hscale : 0 ≤ (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hlogpos _)
  have h := mul_le_mul_of_nonneg_right hC hscale
  rw [pow_succ]
  nlinarith only [h]

/-- DOV Theorem 6.3, Step 4: an eventual event inclusion costs at most the
number of excluded initial ranks, for per-rank probability measures. -/
theorem airy_passage_finite_prefix {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω) (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (E F : ℕ → Set Ω) (N : ℕ) (hEF : ∀ n ≥ N, E n ⊆ F n) :
    (∑' n, μ n (E n)) ≤ (N : ENNReal) + ∑' n, μ n (F n) := by
  let f : ℕ → ENNReal := fun n => μ n (E n)
  let g : ℕ → ENNReal := fun n => μ n (F n)
  have hsplitf : (∑ i ∈ Finset.range N, f i) + (∑' i, f (i + N)) = ∑' i, f i :=
    (ENNReal.summable : Summable (fun i => f (i + N))).sum_add_tsum_nat_add'
  have hsplitg : (∑ i ∈ Finset.range N, g i) + (∑' i, g (i + N)) = ∑' i, g i :=
    (ENNReal.summable : Summable (fun i => g (i + N))).sum_add_tsum_nat_add'
  have hprefix : (∑ i ∈ Finset.range N, f i) ≤ (N : ENNReal) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ENNReal) := by
        apply Finset.sum_le_sum
        intro i _
        have : MeasureTheory.IsProbabilityMeasure (μ i) := hμ i
        simpa only [MeasureTheory.measure_univ] using (MeasureTheory.measure_mono (μ := μ i)
          (Set.subset_univ (E i)))
      _ = _ := by simp
  have htail : (∑' i, f (i + N)) ≤ ∑' i, g i := by
    calc
      _ ≤ ∑' i, g (i + N) := tsum_le_tsum fun i =>
        MeasureTheory.measure_mono (hEF (i + N) (Nat.le_add_left N i))
      _ ≤ _ := by rw [← hsplitg]; exact le_add_left le_rfl
  rw [← hsplitf]
  exact add_le_add hprefix htail

/-- DOV Theorem 6.3, Step 4: conditional on the centered Brownian, two-sided
linear and sparse, and coupling error sums, the coupled readout has summable
error at the optimized exponent with one additional logarithm. -/
theorem airy_passage_optimized_summable_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → MeasureTheory.Measure Ω) (hμ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
    (xy : ℕ → TimeInterval) (H R X : (n : ℕ) → Ω → RowProfiles n)
    (A : ℕ → Ω → ℝ) (b : ℕ → ℝ) (d : ℕ)
    (hH : (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d <
      |lastPassage (H n ω) (xy n) - b n|}) < ⊤)
    (hR : (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d <
      |lastPassage (R n ω) (xy n)|}) < ⊤)
    (hRneg : (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d <
      |lastPassage (-(R n ω)) (xy n)|}) < ⊤)
    (hX : (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d <
      |lastPassage (X n ω) (xy n)|}) < ⊤)
    (hXneg : (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d <
      |lastPassage (-(X n ω)) (xy n)|}) < ⊤)
    (hcouple : (∑' n, μ n {ω | A n ω ≠ lastPassage (H n ω + R n ω + X n ω) (xy n)}) < ⊤) :
    (∑' n, μ n {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ (d + 1) <
      |A n ω - b n|}) < ⊤ := by
  let q : ℕ → ℝ := fun n => (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ d
  -- Sum the centered Brownian and both signed error bounds, including coupling.
  have hsum := airy_passage_summable_error μ xy H R X A b q q q
    hH hR hRneg hX hXneg hcouple
  -- One extra logarithm absorbs the three equal terms past a finite rank.
  obtain ⟨N, hN⟩ := airy_passage_log_absorption 3 d
  let E : ℕ → Set Ω := fun n => {ω | (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ (d + 1) < |A n ω - b n|}
  let F : ℕ → Set Ω := fun n => {ω | q n + q n + q n < |A n ω - b n|}
  have hEF : ∀ n ≥ N, E n ⊆ F n := by
    intro n hn ω hω
    change (n : ℝ) ^ (3 / 7 : ℝ) * Real.log n ^ (d + 1) < |A n ω - b n| at hω
    change q n + q n + q n < |A n ω - b n|
    have hlarge := hN n hn
    change 3 * q n ≤ _ at hlarge
    linarith
  -- The prefix contains at most N units of probability mass.
  have hp := airy_passage_finite_prefix μ hμ E F N hEF
  exact lt_of_le_of_lt hp (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top N, hsum⟩)

end PathLaws.DL

end
