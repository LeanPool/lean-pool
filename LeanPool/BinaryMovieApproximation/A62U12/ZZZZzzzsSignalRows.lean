/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzjTwoPhysicalLaws

/-! The S3 flank intervals force the actual index-zero A word. Short B
intervals, and all B durations to the right of the last cut, are neutral. -/

@[expose] public section
noncomputable section


namespace A62U12.Ideal
open A62U12.Bridge A62U12.Family A62U12.Mark A62U12.Accuracy MeasureTheory Set Real
open scoped ENNReal NNReal
theorem word_zero_only (k : ℕ) {t : ℝ} (ht : t ≤ threshold (2 ^ (k + 1)) 1) (x : Word k)
    (hx : x ≠ 0) : wordRow k t x = 0 := by
  have n : 1 < 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
  have eq : (wordIndex k (0 : Word k)).val = 0 := by simp [word_index_msb]
  have one : wordRow k t 0 = 1 := by
    simp [wordRow, quantRow, eq, A62U12.Family.survive, n.not_ge, above, not_lt.mpr ht]
  have two :=
    Finset.sum_le_sum_of_subset_of_nonneg (s := ({0, x} : Finset (Word k))) (t := Finset.univ)
      (f := fun z => wordRow k t z) (Finset.subset_univ _)
      (fun i _ _ => (word_row_prob k t).1 i)
  rw [Finset.sum_insert (by simp [Ne.symm hx]), Finset.sum_singleton, one,
    (word_row_prob k t).2] at two
  linarith [(word_row_prob k t).1 x]
theorem parity_neutral {c t : ℝ} (h : t ≤ lo c ∨ hi c < t) (x : ZMod 2) : parityRow c t x=1/2 := by
  have l : lo c≤c := sub_le_self _ (log_nonneg (by norm_num : (1:ℝ)≤3/2))
  have r : c≤hi c := le_add_of_nonneg_right (log_nonneg (by norm_num))
  rcases h with h|h
  · simp [parityRow,pulse,above,not_lt.mpr h,not_lt.mpr (h.trans l),not_lt.mpr (h.trans
    (l.trans r))]
  · norm_num [parityRow,pulse,above,h,l.trans_lt (r.trans_lt h),r.trans_lt h]
/-- Nonnegative durations in the interval `(u,v]`. -/
def times (u v : ℝ) : Set ℝ≥0 := {t | u<(t:ℝ) ∧ (t:ℝ)≤v}
theorem times_meas (u v : ℝ) : MeasurableSet (times u v) :=
  (measurableSet_Ioc.preimage measurable_coe_nnreal_real)
theorem vanish_word (k c hc) (u v : ℝ) (hv : v ≤ threshold (2 ^ (k + 1)) 1) (x : Word k) (hx : x ≠
    0) :
    dwell k c hc false x (times u v)=0 := by
  unfold dwell
  rw [withDensity_apply _ (times_meas ..)]
  apply setLIntegral_eq_zero (times_meas ..)
  intro t ht
  change ENNReal.ofReal (age t*wordRow k t x/_)=0
  simp [word_zero_only k (ht.2.trans hv) x hx]
theorem neutral_dwell (k c hc) (x : ZMod 2) {E : Set ℝ≥0} (mE : MeasurableSet E)
    (h : ∀ t ∈ E, (t : ℝ) ≤ lo c ∨ hi c < t) : dwell k c hc true x E=expLaw E := by
  unfold dwell expLaw
  rw [withDensity_apply _ mE,withDensity_apply _ mE]
  apply setLIntegral_congr_fun mE;intro t ht
  change ENNReal.ofReal (age t*parityRow c t x/target (parityRow c) x)=_
  rw [parity_calibration c hc,parity_neutral (h t ht)]
  congr 1;norm_num [unif,lift]
theorem depleted_dwell (k c hc) {E : Set ℝ≥0} (mE : MeasurableSet E)
    (h : ∀ t ∈ E, c < (t : ℝ) ∧ (t : ℝ) ≤ hi c) : dwell k c hc true (0:ZMod 2) E=0 := by
  unfold dwell
  rw [withDensity_apply _ mE]
  apply setLIntegral_eq_zero mE;intro t ht
  change ENNReal.ofReal (age t*parityRow c t 0/_)=0
  simp [parity_empty_bin c t (h t ht).1 (h t ht).2]
end A62U12.Ideal
