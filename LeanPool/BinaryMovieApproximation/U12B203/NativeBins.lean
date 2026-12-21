/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.ExponentialMixture
public import LeanPool.BinaryMovieApproximation.U12B197.PhysicalDurations

/-! The spectral monotonicity is for genuinely positive residence
bins on the actual matched selector, not a conditional or surrogate law. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B169 U12B200 U12B197
open U12B179 U12B182 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal NNReal
noncomputable section





theorem positive_exp_tail (lam : ℝ) (lp : 0 < lam) (a : ℝ) (a0 : 0 ≤ a) :
    positiveExp lam (Ioi a)=ENNReal.ofReal (Real.exp (-lam*a)) := by
  have incl : Ioi a⊆Ioi (0:ℝ) := fun _ h=>a0.trans_lt h
  rw [positive_exp_apply lam measurableSet_Ioi,inter_eq_left.mpr incl]
  simp only [expWeight,ENNReal.ofReal_mul lp.le]
  have m : Measurable (fun t : ℝ=>ENNReal.ofReal (Real.exp (-lam*t))) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  rw [lintegral_const_mul _ m,←ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr lp) a)
    (ae_of_all _ fun t=>(Real.exp_pos (-lam*t)).le),
    integral_exp_mul_Ioi (neg_lt_zero.mpr lp),←ENNReal.ofReal_mul lp.le]
  congr 1
  field_simp [lp.ne']

theorem positive_exp_bin_real (lam : ℝ) (lp : 0 < lam) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    (positiveExp lam (Ioc a b)).toReal=Real.exp (-lam*a)-Real.exp (-lam*b) := by
  let μ := positiveExp lam
  let _ : IsProbabilityMeasure μ := positive_exp_probability lam lp
  have dis : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr (fun _ h j=>not_lt_of_ge h.2 j)
  have eq : Ioc a b∪Ioi b=Ioi a := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (q|r)
      · exact q.1
      · exact ab.trans_lt r
    · intro e
      rcases le_or_gt t b with l|g
      · exact Or.inl ⟨e,l⟩
      · exact Or.inr g
  have h : μ (Ioi a)=μ (Ioc a b)+μ (Ioi b) := by
    rw [←eq,measure_union dis measurableSet_Ioi]
  have g := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at g
  have a' : (μ (Ioi a)).toReal=Real.exp (-lam*a) := by
    rw [show μ (Ioi a)=_ from positive_exp_tail lam lp a a0,ENNReal.toReal_ofReal
      (Real.exp_pos _).le]
  have b' : (μ (Ioi b)).toReal=Real.exp (-lam*b) := by
    rw [show μ (Ioi b)=_ from positive_exp_tail lam lp b (a0.trans ab),ENNReal.toReal_ofReal
      (Real.exp_pos _).le]
  rw [a',b'] at g
  change (μ (Ioc a b)).toReal=_
  linarith

theorem positive_exp_ordered_bins (lam : ℝ) (lp : 0 < lam) {a b width : ℝ}
    (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ width) :
    positiveExp lam (Ioc b (b+width))≤positiveExp lam (Ioc a (a+width)) := by
  let _ := positive_exp_probability lam lp
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [positive_exp_bin_real lam lp (a0.trans ab) (le_add_of_nonneg_right w0),
    positive_exp_bin_real lam lp a0 (le_add_of_nonneg_right w0)]
  have factor (s : ℝ) :
      Real.exp (-lam*s)-Real.exp (-lam*(s+width))=
        Real.exp (-lam*s)*(1-Real.exp (-lam*width)) := by
    rw [show -lam*(s+width)=(-lam*s)+(-lam*width) by ring,Real.exp_add]
    ring
  rw [factor,factor]
  apply mul_le_mul_of_nonneg_right
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ab (neg_nonpos.mpr lp.le))
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr lp.le) w0))

theorem atomic_exp_ordered_bins {I : Type*} [Fintype I] (b lam : I → ℝ) (lp : ∀ i, 0 < lam i)
    {a s width : ℝ} (a0 : 0 ≤ a) (as' : a ≤ s) (w0 : 0 ≤ width) :
    atomicExpMixture b lam (Ioc s (s+width))≤atomicExpMixture b lam (Ioc a (a+width)) := by
  rw [atomicExpMixture,_root_.sum_apply,_root_.sum_apply]
  simp only [_root_.smul_apply,smul_eq_mul]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_right (positive_exp_ordered_bins (lam i)
    (lp i) a0 as' w0) _)

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_selected_overlap_bins (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) {a b width : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ width) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
    H (Ioc b (b + width)) ≤ H (Ioc a (a + width)) := by
  intro r H
  obtain ⟨weight, lam, _, lp, _, E⟩ :=
    original_selected_exponential_mixture C P law seed d hk r0 mG
  have e : H = atomicExpMixture weight lam := E
  rw [e]
  exact atomic_exp_ordered_bins weight lam lp a0 ab w0

include law in
/-- Genuine finite-rival zero-hole consequence for the original
physically selected duration: an empty earlier equal-width
nonnegative bin forces the later one empty. -/
theorem original_no_empty_early_bin (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) {a b width : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ width) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let F := r⁻¹ • physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)
    F (Ioc a (a + width)) = 0 → F (Ioc b (b + width)) = 0 := by
  intro r F zero
  let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
  have S : selectedPriceSpec C d k r F H :=
    original_physical_duration_price C P law seed d k hk r0 mG
  have h : H (Ioc b (b + width)) ≤ H (Ioc a (a + width)) :=
    native_selected_overlap_bins C P law seed d hk r0 mG a0 ab w0
  have p := h.trans (Measure.le_iff.mp S.2.1 (Ioc a (a + width)) measurableSet_Ioc)
  rw [zero] at p
  exact S.1.1 (le_antisymm p bot_le)

end
end U12B203
