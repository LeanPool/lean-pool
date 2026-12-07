/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationAlmostSure

/-! Almost-sure weighted normality from exact finite iid block variances.
All probability vectors are allowed, including zero coordinates. -/

@[expose] public section


namespace Agafonov
open MeasureTheory Filter
open scoped BigOperators ENNReal
open Topology

/-- The finite variance window contains exactly the sampled starts in one phase. -/
theorem finiteResidueCount_prefix_window {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (m s : ℕ) (hs : s < w.length) :
    finiteResidueCount w (prefixList x (m * w.length + (w.length - 1))) s =
      stepBlockCount x w w.length s m := by
  rw [finiteResidueCount_eq_sum w _ m s hs (prefix_length _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  apply finiteBlockIndicator_prefix
  have hj' := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have hk : 1 ≤ w.length := by omega
  nlinarith [Nat.sub_add_cancel hk]

/-- Sampled block counts are monotone in the number of sampled starts. -/
theorem stepBlockCount_monotone {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (d s : ℕ) : Monotone (stepBlockCount x w d s) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

namespace LetterDistribution
variable {b : ℕ}

/-- The blocking-normality event is Borel measurable, before any measure-one claim. -/
theorem measurableSet_isWeightedBlockingNormal (α : LetterDistribution b) :
    MeasurableSet {x : ℕ → Fin b | IsWeightedBlockingNormal α x} := by
  simp only [IsWeightedBlockingNormal, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro w
  apply MeasurableSet.iInter
  intro hw
  apply measurableSet_tendsto
  intro n
  have h := DoobSelection.measurable_historyFunction
    (n * w.length + (w.length - 1))
    (fun u : List (Fin b) => (finiteResidueCount w u 0 : ℝ) / n)
  convert h using 1
  funext x
  change _ = (finiteResidueCount w (prefixList x _) 0 : ℝ) / n
  rw [finiteResidueCount_prefix_window x w n 0 hw]

/-- The original sliding-normality event is Borel measurable. -/
theorem measurableSet_isWeightedNormal (α : LetterDistribution b) :
    MeasurableSet {x : ℕ → Fin b | IsWeightedNormal α x} := by
  simp_rw [isWeightedNormal_iff_blocking]
  exact α.measurableSet_isWeightedBlockingNormal

/-- Polynomial deviation bound for a sampled-block frequency under the genuine
Bernoulli measure; this does not assert an exponential tail bound. -/
theorem measure_stepBlockCount_deviation_le (α : LetterDistribution b)
    (w : List (Fin b)) (m s : ℕ) (hs : s < w.length) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    α.bernoulli {x | ε ≤ |(stepBlockCount x w w.length s m : ℝ) / m - α.wordMass w|} ≤
      ENNReal.ofReal (1 / (m : ℝ) / ε ^ 2) := by
  classical
  let t := m * w.length + (w.length - 1)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hevent :
      {x | ε ≤ |(stepBlockCount x w w.length s m : ℝ) / m - α.wordMass w|} =
      {x | (fun u : Fin t → Fin b =>
        ε ≤ |(finiteResidueCount w (List.ofFn u) s : ℝ) / m - α.wordMass w|)
          (fun i => x i)} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← finiteResidueCount_prefix_window x w m s hs]
    rfl
  rw [hevent, α.bernoulli_prefix_predicate t
    (fun u : Fin t → Fin b =>
      ε ≤ |(finiteResidueCount w (List.ofFn u) s : ℝ) / m - α.wordMass w|)]
  apply ENNReal.ofReal_le_ofReal
  apply (finite_weighted_chebyshev_div
    (fun u : Fin t → Fin b => α.wordMass (List.ofFn u))
    (fun u => (finiteResidueCount w (List.ofFn u) s : ℝ) / m - α.wordMass w)
    ε (fun u => α.wordMass_nonneg _) hε).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
  have heq (u : Fin t → Fin b) :
      ((finiteResidueCount w (List.ofFn u) s : ℝ) / m - α.wordMass w)^2 =
      ((finiteResidueCount w (List.ofFn u) s : ℝ) - m * α.wordMass w)^2 / (m : ℝ)^2 := by
    field_simp
  simp_rw [heq, ← mul_div_assoc]
  rw [← Finset.sum_div, α.variance_finiteResidueCount w m s hs]
  have hp0 := α.wordMass_nonneg w
  have hp1 := α.wordMass_le_one w
  have hv : (m : ℝ) * α.wordMass w * (1 - α.wordMass w) ≤ m := by
    nlinarith [mul_nonneg hmR.le (sq_nonneg (α.wordMass w)),
      mul_nonneg hmR.le (sub_nonneg.mpr hp1)]
  calc
    _ ≤ (m : ℝ) / (m : ℝ)^2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = _ := by field_simp

/-- The block-frequency strong law at any reduced phase, without full support. -/
theorem ae_stepBlockFrequency_tendsto (α : LetterDistribution b)
    (w : List (Fin b)) (s : ℕ) (hs : s < w.length) :
    ∀ᵐ x ∂α.bernoulli,
      Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
        atTop (𝓝 (α.wordMass w)) := by
  have hsq : ∀ᵐ x ∂α.bernoulli,
      Tendsto (fun n : ℕ => (stepBlockCount x w w.length s ((n + 1)^2) : ℝ) /
        ((n + 1)^2 : ℕ)) atTop (𝓝 (α.wordMass w)) := by
    apply ae_tendsto_of_quadratic_tail α.bernoulli _ _ 1
    intro n ε hε
    have h := α.measure_stepBlockCount_deviation_le w ((n + 1)^2) s hs (by positivity) ε hε
    push_cast at h ⊢
    exact h
  filter_upwards [hsq] with x hx
  exact tendsto_div_of_square_subsequence _ _
    (fun m n hmn => Nat.cast_le.mpr (stepBlockCount_monotone x w w.length s hmn)) hx

/-- Almost every Bernoulli stream is blocking normal for every finite word. -/
theorem ae_isWeightedBlockingNormal (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, IsWeightedBlockingNormal α x := by
  apply ae_all_iff.mpr
  intro w
  by_cases hw : 0 < w.length
  · filter_upwards [α.ae_stepBlockFrequency_tendsto w 0 hw] with x hx
    exact fun _ => hx
  · exact Filter.Eventually.of_forall (fun x h => False.elim (hw h))

/-- Almost every Bernoulli stream is weighted normal, also on the boundary simplex. -/
theorem ae_isWeightedNormal (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, IsWeightedNormal α x := by
  filter_upwards [α.ae_isWeightedBlockingNormal] with x hx
  exact hx.isWeightedNormal

/-- The almost-sure assertion is simultaneous for every word and every offset. -/
theorem ae_all_stepBlockFrequency_tendsto (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, ∀ w : List (Fin b), 0 < w.length → ∀ s : ℕ,
      Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
        atTop (𝓝 (α.wordMass w)) := by
  filter_upwards [α.ae_isWeightedNormal] with x hx
  exact (isWeightedBorelNormal_iff_all_phases α x).mp hx.isWeightedBorelNormal

/-- The null-set form of the strong law, matching Huang and Mayordomo, Theorem 8.13
for single letters. -/
theorem measure_not_isWeightedNormal (α : LetterDistribution b) :
    α.bernoulli {x | ¬ IsWeightedNormal α x} = 0 :=
  ae_iff.mp α.ae_isWeightedNormal

/-- Weighted-normal streams form a set of Bernoulli measure one. -/
theorem measure_isWeightedNormal (α : LetterDistribution b) :
    α.bernoulli {x | IsWeightedNormal α x} = 1 := by
  calc
    _ = α.bernoulli Set.univ := measure_congr (by
      filter_upwards [α.ae_isWeightedNormal] with x hx
      exact ⟨fun _ => Set.mem_univ _, fun _ => hx⟩)
    _ = 1 := measure_univ

/-- One probability-one set satisfies sliding, blocking, and all shifted blocking
conventions simultaneously. -/
theorem ae_normality_all_conventions (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, IsWeightedNormal α x ∧ IsWeightedBlockingNormal α x ∧
      IsWeightedBorelNormal α x ∧
      ∀ s : ℕ, IsWeightedBlockingNormal α (fun i => x (s + i)) := by
  filter_upwards [α.ae_isWeightedNormal] with x hx
  exact ⟨hx, hx.isWeightedBlockingNormal, hx.isWeightedBorelNormal,
    (isWeightedNormal_iff_all_shifts_blocking α x).mp hx⟩

/-- The simple-normality assertion of Huang and Mayordomo, Theorem 8.13,
simultaneously in all letters. -/
theorem ae_simple_frequency (α : LetterDistribution b) :
    ∀ᵐ x ∂α.bernoulli, ∀ a : Fin b,
      Tendsto (fun n : ℕ => (blockCount x [a] n : ℝ) / n) atTop (𝓝 (α.prob a)) := by
  filter_upwards [α.ae_isWeightedNormal] with x hx a
  simpa only [wordMass_cons, wordMass_nil, mul_one] using hx [a]

/-- The literal null exceptional set in the simple-normality source assertion. -/
theorem measure_not_simple_frequency (α : LetterDistribution b) :
    α.bernoulli {x | ¬ ∀ a : Fin b,
      Tendsto (fun n : ℕ => (blockCount x [a] n : ℝ) / n) atTop (𝓝 (α.prob a))} = 0 :=
  ae_iff.mp α.ae_simple_frequency

/-- In particular, every probability vector admits a weighted-normal stream. -/
theorem exists_isWeightedNormal (α : LetterDistribution b) :
    ∃ x : ℕ → Fin b, IsWeightedNormal α x :=
  α.ae_isWeightedNormal.exists

end LetterDistribution

/-- The uniform specialization also supplies an input to the classical theorem. -/
theorem exists_isNormal {b : ℕ} (hb : 0 < b) : ∃ x : ℕ → Fin b, IsNormal x := by
  obtain ⟨x, hx⟩ := (LetterDistribution.uniform b hb).exists_isWeightedNormal
  exact ⟨x, (isWeightedNormal_uniform_iff hb x).mp hx⟩

end Agafonov
