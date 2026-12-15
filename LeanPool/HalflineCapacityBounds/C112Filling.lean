/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-! The occupation step of Theorem 1, allowing an arbitrary index type and
counting each positive eigenmode by its own index. -/

@[expose] public section

namespace C112

variable {ι : Type*}

private theorem summable_weighted_occupations {weight w : ι → ℝ}
    (hweight : ∀ i, 0 ≤ weight i) (hsum : Summable weight) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∀ i, w i ≤ 1) : Summable (fun i => weight i * w i) :=
  hsum.of_nonneg_of_le (fun i => mul_nonneg (hweight i) (hw₀ i)) (fun i => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw₁ i) (hweight i))

/-- With total occupation at most the number of selected modes, the weighted
occupation is bounded by filling the selected leading modes. The threshold may
coincide with an eigenvalue and includes ties. -/
theorem leading_occupation_bound {weight w : ι → ℝ}
    (hweight : ∀ i, 0 ≤ weight i) (hsum : Summable weight)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1) (hsw : Summable w)
    (s : Finset ι) (hcount : (∑' i, w i) ≤ s.card)
    (r : ℝ) (hr : 0 ≤ r) (hin : ∀ i ∈ s, r ≤ weight i)
    (hout : ∀ i ∉ s, weight i ≤ r) :
    (∑' i, weight i * w i) ≤ ∑ i ∈ s, weight i := by
  classical
  let d : ι → ℝ := fun i => if i ∈ s then weight i - r else 0
  have hd : Summable d := summable_of_ne_finset_zero (s := s) (fun i hi => by simp [d, hi])
  have hh : (∑' i, d i) = ∑ i ∈ s, weight i - (s.card : ℝ) * r := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [d, hi])]
    simp [d, Finset.sum_sub_distrib]
  have hp (i : ι) : weight i * w i ≤ r * w i + d i := by
    by_cases hi : i ∈ s
    · have he := mul_le_mul_of_nonneg_left (hw₁ i) (sub_nonneg.mpr (hin i hi))
      simp only [d, ite_eq_left hi]
      nlinarith
    · simpa [d, hi] using mul_le_mul_of_nonneg_right (hout i hi) (hw₀ i)
  have hcomp := (summable_weighted_occupations hweight hsum hw₀ hw₁).tsum_le_tsum hp
    ((hsw.mul_left r).add hd)
  rw [(hsw.mul_left r).tsum_add hd, tsum_mul_left, hh] at hcomp
  have hc := mul_le_mul_of_nonneg_left hcount hr
  nlinarith

/-- Filling the chosen finite set gives the exact fixed-particle maximum in
occupation coordinates. No ordering assumption is imposed inside tied modes. -/
theorem leading_occupation_maximum {weight : ι → ℝ} (hweight : ∀ i, 0 ≤ weight i)
    (hsum : Summable weight) (s : Finset ι) (r : ℝ) (hr : 0 ≤ r)
    (hin : ∀ i ∈ s, r ≤ weight i) (hout : ∀ i ∉ s, weight i ≤ r) :
    IsGreatest {x : ℝ | ∃ w : ι → ℝ, Summable w ∧ (∑' i, w i) = s.card ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ x = (∑' i, weight i * w i)}
      (∑ i ∈ s, weight i) := by
  classical
  constructor
  · let w : ι → ℝ := fun i => if i ∈ s then 1 else 0
    have hw (i : ι) (hi : i ∉ s) : w i = 0 := by simp [w, hi]
    refine ⟨w, summable_of_ne_finset_zero hw, ?_, ?_, ?_, ?_⟩
    · rw [tsum_eq_sum hw]
      simp [w]
    · intro i
      simp only [w]
      split <;> norm_num
    · intro i
      simp only [w]
      split <;> norm_num
    · rw [tsum_eq_sum (s := s) (fun i hi => by simp [hw i hi])]
      simp [w]
  · rintro x ⟨w, hsw, hcount, hw₀, hw₁, rfl⟩
    exact leading_occupation_bound hweight hsum hw₀ hw₁ hsw s hcount.le r hr hin hout

/-- Finite-mean occupations cannot saturate the trace when strictly positive
weights occur on infinitely many modes. -/
theorem finite_occupation_lt_total {weight w : ι → ℝ} (hweight : ∀ i, 0 ≤ weight i)
    (hsum : Summable weight) (hinfinite : {i | 0 < weight i}.Infinite)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1) (hsw : Summable w) :
    (∑' i, weight i * w i) < ∑' i, weight i := by
  have hbelow (i : ι) : weight i * w i ≤ weight i := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw₁ i) (hweight i)
  obtain ⟨i, hi, hwi⟩ : ∃ i, 0 < weight i ∧ w i < 1 := by
    by_contra! h
    have hzero := hsw.tendsto_cofinite_zero
    have hevent : ∀ᶠ i in Filter.cofinite, w i < 1 :=
      hzero.eventually_lt_const (by norm_num)
    have hfinite : {i | ¬ w i < 1}.Finite := hevent
    exact hinfinite (hfinite.subset fun i hi => not_lt.mpr (h i hi))
  apply Summable.tsum_lt_tsum hbelow (i := i)
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hwi hi
  · exact summable_weighted_occupations hweight hsum hw₀ hw₁
  · exact hsum

/-- A summable positive spectrum with infinitely many modes has actual leading
sets of every finite size, counted with multiplicity. -/
theorem exists_leading_positive_modes {weight : ι → ℝ} (hsum : Summable weight)
    (hinfinite : {i | 0 < weight i}.Infinite) (N : ℕ) :
    ∃ s : Finset ι, s.card = N ∧ (∀ i ∈ s, 0 < weight i) ∧
      (∀ i ∈ s, ∀ j ∉ s, weight j ≤ weight i) := by
  classical
  induction N with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨s, hcard, hpos, hlead⟩ := ih
    have hne : ({i | 0 < weight i} \ (s : Set ι)).Nonempty :=
      (hinfinite.sdiff s.finite_toSet).nonempty
    obtain ⟨i₀, hi₀, hi₀s⟩ := hne
    have hfinite : {i | weight i₀ ≤ weight i}.Finite := by
      have hcof := hsum.tendsto_cofinite_zero.eventually_lt_const (show 0 < weight i₀ from hi₀)
      exact (show {i | ¬ weight i < weight i₀}.Finite from hcof).subset
        (fun i hi => not_lt.mpr hi)
    let S := hfinite.toFinset.filter fun i => i ∉ s
    have hmem₀ : i₀ ∈ S := by
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨(show weight i₀ ≤ weight i₀ from le_rfl), hi₀s⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image weight ⟨i₀, hmem₀⟩
    have his : i ∉ s := (Finset.mem_filter.mp hi).2
    have hibound : weight i₀ ≤ weight i := hmax i₀ hmem₀
    refine ⟨insert i s, by simp [his, hcard], ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi₀.trans_le hibound
      · exact hpos j hj
    · intro j hj k hk
      have hks : k ∉ s := fun h => hk (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · by_cases h : weight i₀ ≤ weight k
        · exact hmax k (by simp [S, h, hks])
        · exact (lt_of_not_ge h).le.trans hibound
      · exact hlead j hj k hks

end C112

end
