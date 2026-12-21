/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.KFisherEnergy

/-! The actual adjacent-bin Fisher lower, including existence of witness
times and the positive part when the bins point in the wrong direction. -/

@[expose] public section
noncomputable section
namespace A62U12
open Set MeasureTheory
theorem bin_low_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, (b-a)*f t ≤ ∫ v in a..b, f v := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab
    (intervalIntegrable_const (c:=f t)) ((uIcc_of_le hab ▸ hf).intervalIntegrable)
    (fun v hv => (isMinOn_iff.mp hm) v hv)
  exact ⟨t,ht,by simpa [intervalIntegral.integral_const,smul_eq_mul] using h⟩

theorem bin_high_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, (∫ v in a..b, f v) ≤ (b-a)*f t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((uIcc_of_le hab ▸ hf).intervalIntegrable) (intervalIntegrable_const (c:=f t))
    (fun v hv => (isMaxOn_iff.mp hm) v hv)
  exact ⟨t,ht,by simpa [intervalIntegral.integral_const,smul_eq_mul] using h⟩

theorem root_endpoint_gap {B D l r fl fr X Y : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hl : l ≤ B) (hr : B ≤ r) (hfl : 0 ≤ fl) (hfr : 0 ≤ fr)
    (hX : D * fl ≤ X) (hY : Y ≤ D * fr) :
    B/D * (gap Y X)^2 ≤ (Real.sqrt (r*fr) - Real.sqrt (l*fl))^2 := by
  have hbd := div_pos hB hD
  have h1 : B/D*Y ≤ r*fr := calc
    _ ≤ B/D*(D*fr) := mul_le_mul_of_nonneg_left hY hbd.le
    _ = B*fr := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hfr
  have h2 : l*fl ≤ B/D*X := calc
    _ ≤ B*fl := mul_le_mul_of_nonneg_right hl hfl
    _ = B/D*(D*fl) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hX hbd.le
  have hh1 := Real.sqrt_le_sqrt h1; have hh2 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul hbd.le] at hh1 hh2
  by_cases h : Real.sqrt X ≤ Real.sqrt Y
  · rw [gap,max_eq_left (sub_nonneg.mpr h)]
    have hg : Real.sqrt (B/D)*(Real.sqrt Y-Real.sqrt X) ≤
        Real.sqrt (r*fr)-Real.sqrt (l*fl) := by linarith
    have hq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h)) hg 2
    simpa only [mul_pow,Real.sq_sqrt hbd.le] using hq
  · rw [gap,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]; simp [sq_nonneg]

/-- I bounds the energy on subintervals of the two bins; e.g. take the
whole positive-time scale Fisher integral. The bin probabilities are not
independent input witness values: witness times are extracted from the integrals. -/
theorem fisher_from_adjacent_bins (f d : ℝ → ℝ) {B u s X Y I : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hbs : 0 < B - s)
    (hp : ∀ t ∈ Icc (B - s) (B + s), 0 < f t)
    (hd : ∀ t ∈ Icc (B - s) (B + s), HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Icc (B - s) (B + s)))
    (hX : u * (∫ t in B - s..B, f t) ≤ X) (hY : Y ≤ u * (∫ t in B..B + s, f t))
    (henergy : ∀ a b, B - s ≤ a → a ≤ b → b ≤ B + s → (∫ t in a..b, scoreEnergy f d t) ≤ I) :
    (2*B*(B-s)/(u*s^2))*(gap Y X)^2 ≤ I := by
  have hB : 0 < B := by linarith
  have hD := mul_pos hu hs
  have hf : ContinuousOn f (Icc (B-s)
    (B+s)) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hfa⟩ := bin_low_point (show B-s ≤ B by linarith)
    (hf.mono (Icc_subset_Icc_right (show B ≤ B+s by linarith)))
  obtain ⟨b,hb,hfb⟩ := bin_high_point (show B ≤ B+s by linarith)
    (hf.mono (Icc_subset_Icc_left (show B-s ≤ B by linarith)))
  have hab := ha.2.trans hb.1
  have hinc : uIcc a b ⊆ Icc (B-s) (B+s) := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
  have hgap := root_endpoint_gap hB hD ha.2 hb.1 (hp _ (hinc left_mem_uIcc)).le
    (hp _ (hinc right_mem_uIcc)).le
    (show u*s*f a ≤ X by nlinarith [mul_le_mul_of_nonneg_left hfa hu.le])
    (show Y ≤ u*s*f b by nlinarith [mul_le_mul_of_nonneg_left hfb hu.le])
  have hI := henergy a b ha.1 hab hb.2
  have he : 4*a*(Real.sqrt (b*f b)-Real.sqrt (a*f a))^2 ≤ (b-a)*I := by
    rcases eq_or_lt_of_le hab with he|he
    · subst b; simp
    · exact (local_fisher_lower f d (hbs.trans_le ha.1) he
        (fun t ht => hp t (hinc ht)) (fun t ht => hd t (hinc ht)) (hc.mono hinc)).trans
        (mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab))
  have hIpos : 0 ≤ I := by simpa using henergy a a ha.1 (le_refl _) (hab.trans hb.2)
  have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4*(B-s) by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show 4*(B-s) ≤ 4*a by linarith [ha.1])
    (sq_nonneg (Real.sqrt (b*f b)-Real.sqrt (a*f a)))
  have h3 := mul_le_mul_of_nonneg_right (show b-a ≤ 2*s by linarith [ha.1,hb.2]) hIpos
  have hout : 4*(B-s)*(B/(u*s)*(gap Y X)^2) ≤ 2*s*I := by linarith
  field_simp [hu.ne',hs.ne'] at hout ⊢; linarith
end A62U12
