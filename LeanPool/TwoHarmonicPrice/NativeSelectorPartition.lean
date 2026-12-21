/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorSmoothScores

/-! Smooth circle partitions with almost surely eventual disjointness. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology ContDiff

namespace C201.AppendixB.Selector.Patches

variable {ι : Type*} [Fintype ι]

/-- The product of smooth transitions comparing one cell’s score with every other score. -/
def raw (k : ℕ) (i : ι) (s : SelectorCircle) : ℝ :=
  ∏ j : ι, Real.smoothTransition (1 + k * (score j s - score i s))

theorem raw_nonneg (k : ℕ) (i : ι) (s : SelectorCircle) : 0 ≤ raw k i s :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem raw_le_one (k : ℕ) (i : ι) (s : SelectorCircle) : raw k i s ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ _ => Real.smoothTransition.le_one _)

theorem raw_winner (k : ℕ) (i : ι) (s : SelectorCircle)
    (hi : ∀ j : ι, score i s ≤ score j s) : raw k i s = 1 := by
  apply Finset.prod_eq_one
  intro j _
  exact
    Real.smoothTransition.one_of_one_le
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hi j))))

theorem raw_continuous (k : ℕ) (i : ι) : Continuous (raw k i) := by
  apply continuous_finsetProd
  intro j _
  exact
    Real.smoothTransition.continuous.comp
      (continuous_const.add
        (continuous_const.mul ((score_continuous j).sub (score_continuous i))))

theorem raw_smooth (k : ℕ) (i : ι) :
    ContDiff ℝ ∞ (fun x : ℝ => raw k i (x : SelectorCircle)) := by
  apply contDiff_prod
  intro j _
  exact
    Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul ((score_smooth j).sub (score_smooth i))))

/-- Sums the unnormalized patch values over the cells. -/
def total (ι : Type*) [Fintype ι] (k : ℕ) (s : SelectorCircle) :=
  ∑ i : ι, raw k i s

theorem total_le (k : ℕ) (s : SelectorCircle) : total ι k s ≤ Fintype.card ι := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => raw_le_one k (i : ι) s)
  simpa [total] using h

variable [Nonempty ι]

theorem total_ge (k : ℕ) (s : SelectorCircle) : 1 ≤ total ι k s := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun i : ι => score i s) Finset.univ_nonempty
  rw [← raw_winner k i s (fun j => hi j (Finset.mem_univ j))]
  exact Finset.single_le_sum (fun j _ => raw_nonneg k j s) (Finset.mem_univ i)

theorem total_pos (k : ℕ) (s : SelectorCircle) : 0 < total ι k s :=
  zero_lt_one.trans_le (total_ge _ _)

/-- The patch value divided by the sum of all unnormalized patches. -/
def patch (k : ℕ) (i : ι) : C(SelectorCircle, ℝ) :=
  ⟨fun s => raw k i s / total ι k s,
    (raw_continuous k i).div (continuous_finsetSum _ fun j _ => raw_continuous k j)
      (fun s => (total_pos k s).ne')⟩

theorem patch_smooth (k : ℕ) (i : ι) :
    ContDiff ℝ ∞ (fun x : ℝ => patch k i (x : SelectorCircle)) :=
  (raw_smooth k i).div (ContDiff.sum (fun j _ => raw_smooth k j))
    (fun x => (total_pos k (x : SelectorCircle)).ne')

theorem patch_nonneg (k : ℕ) (i : ι) (s : SelectorCircle) : 0 ≤ patch k i s :=
  div_nonneg (raw_nonneg k i s) (total_pos _ _).le

theorem patch_sum (k : ℕ) (s : SelectorCircle) : ∑ i : ι, patch k i s = 1 := by
  change ∑ i : ι, raw k i s / total ι k s = 1
  rw [← Finset.sum_div]
  exact div_self (total_pos k s).ne'

theorem patch_le_one (k : ℕ) (i : ι) (s : SelectorCircle) : patch k i s ≤ 1 :=
  (Finset.single_le_sum (fun j _ => patch_nonneg k j s) (Finset.mem_univ i)).trans_eq
    (patch_sum k s)

theorem patch_loses (i j : ι) (s : SelectorCircle) (h : score i s < score j s) :
    ∀ᶠ k : ℕ in atTop, patch k j s = 0 := by
  have hp := sub_pos.mpr h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (score j s - score i s)))] with
    k hk
  have he := (div_le_iff₀ hp).mp hk
  have hz : raw k j s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (Real.smoothTransition.zero_of_nonpos (by linarith))
  change raw k j s / total ι k s = 0
  rw [hz, zero_div]

/-- The selector points where at least two distinct patches are nonzero. -/
def overlap (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) : Set SelectorCircle :=
  {s | ∃ i j : ι, j ≠ i ∧ patch k i s ≠ 0 ∧ patch k j s ≠ 0}

theorem overlap_measurable (k : ℕ) : MeasurableSet (overlap ι k) := by
  simp only [overlap, ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  exact
    (MeasurableSet.const _).inter
      ((isOpen_ne_fun (patch k i).continuous continuous_const).measurableSet.inter
        ((isOpen_ne_fun (patch k j).continuous continuous_const).measurableSet))

theorem avoids_overlap : ∀ᵐ s ∂selectorHaar, ∀ᶠ k : ℕ in atTop, s ∉ overlap ι k := by
  filter_upwards [scores_distinct (ι := ι)] with s hs
  have pair (i j : ι) : ∀ᶠ k : ℕ in atTop, j ≠ i → patch k i s ≠ 0 → patch k j s = 0 := by
    by_cases h : j = i
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    rcases lt_or_gt_of_ne (hs.ne (Ne.symm h)) with hlt | hlt
    · exact (patch_loses i j s hlt).mono fun k h0 _ _ => h0
    · exact (patch_loses j i s hlt).mono fun k h0 _ hn => (hn h0).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i)] with k hk
  rintro ⟨i, j, hij, hi, hj⟩
  exact hj (hk i j hij hi)

end C201.AppendixB.Selector.Patches
