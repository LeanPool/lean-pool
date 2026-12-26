/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZPLengthBudget
public import LeanPool.BinaryMovieApproximation.A62U12.ZZRNoExplosion

/-! Supports the binary-movie formalization, beginning with `clockBase`. -/

@[expose] public section

noncomputable section

namespace A62U12.Bridge
open A62U12.Mark A62U12.Window MeasureTheory Set Real
open scoped ENNReal NNReal
variable {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
/-- Product of counting measure on marks and the positive-time reference measure. -/
abbrev clockBase (M : Type*) [MeasurableSpace M] := (Measure.count.prod clockVol : Measure
    (Marked M))
/-- Combine an original transition row and a mark-independent refresh row with the given
weights. -/
def mixedK (s d : ℝ≥0∞) (K : M → M → ℝ≥0∞) (R : M → ℝ≥0∞) (i j : M) :=
  s * K i j + d * R j
omit [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem mixedK_sum (s d : ℝ≥0∞) (hs : s + d = 1) {K : M → M → ℝ≥0∞} {R : M → ℝ≥0∞}
    (hK : ∀ i, ∑ j, K i j = 1) (hR : ∑ j, R j = 1) (i : M) : ∑ j, mixedK s d K R i j = 1 := by
  simp [mixedK, Finset.sum_add_distrib, ← Finset.mul_sum, hK, hR, hs]
omit [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem mixedK_draw (s d : ℝ≥0∞) (K : M → M → ℝ≥0∞) (R : M → ℝ≥0∞) (q : Marked M → ℝ≥0∞) :
    regDraw (mixedK s d K R) q = regFresh s d K R q := by
  funext z; simp [regDraw,regFresh,mixedK,refreshed,draw,add_mul,mul_assoc]
theorem weighted_origin (r : M → ℝ≥0∞) (f : Marked M → ℝ≥0∞) (mf : Measurable f)
    (pool : ∀ t : ℝ≥0, ∑ m, r m * f (m, t) = lift age t) :
    (∫⁻ z, (z.2 : ℝ≥0∞) * draw r f z ∂clockBase M) = 1 := by
  have mf' (m : M) : Measurable (fun t : ℝ≥0 => (t : ℝ≥0∞) * (r m * f (m, t))) :=
    (by fun_prop : Measurable (fun t : ℝ≥0 => (t : ℝ≥0∞))).mul
      (measurable_const.mul (mf.comp measurable_prodMk_left))
  unfold clockBase;
  rw [lintegral_prod (fun z : Marked M => (z.2 : ℝ≥0∞) * draw r f z)
      (((by fun_prop : Measurable (fun z : Marked M => (z.2 : ℝ≥0∞))).mul
          (draw_meas r f mf)).aemeasurable),
    lintegral_count, tsum_fintype]
  change (∑ m, ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) * (r m * f (m, t)) ∂clockVol) = _
  rw [← lintegral_finsetSum _ (fun m _ => mf' m)]
  simp_rw [← Finset.mul_sum, pool]; exact origin_exp_mass
theorem weighted_origin_error (r : M → ℝ≥0∞) (hr : ∑ m,
    r m = 1) (b : Marked M → ℝ≥0∞) (mb : Measurable b)
    (e : ℝ≥0∞) (he : ∀ m, (∫⁻ t : ℝ≥0, (t : ℝ≥0∞) * b (m, t) ∂clockVol) ≤ e) :
    (∫⁻ z,(z.2:ℝ≥0∞)*draw r b z ∂clockBase M)≤e := by
  unfold draw; simp_rw [mul_left_comm (↑(_ : ℝ≥0) : ℝ≥0∞) (r _)]
  exact draw_le clockVol r hr (fun z =>
      (z.2:ℝ≥0∞)*b z) ((by fun_prop : Measurable (fun z : Marked M => (z.2:ℝ≥0∞))).mul mb) e he
omit [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] in
theorem origin_credit (a W : ℝ) (ha : 0 < a) (_hW : 0 ≤ W) (color : M → Bool)
    (r : Marked M × Fraction) :
    credit W (origin color r).1 a ≤ ENNReal.ofReal (2 + 4 * W / a) := by
  have h : 0 ≤ (origin color r).1 := mul_nonneg (sub_nonneg.mpr r.2.property.2) r.1.2.val_nonneg
  unfold credit; split
  · apply ENNReal.ofReal_le_ofReal;
    exact
      add_le_add_right
        (div_le_div_of_nonneg_right (by linarith : 4 * (W - (origin color r).1) ≤ 4 * W)
          ha.le)
        _
  · exact zero_le
omit [Fintype M] [MeasurableSingletonClass M] in
theorem initial_count [Finite M] {f : Tape M × Marked M → ℝ≥0∞} (mf : Measurable f) {a W : ℝ}
    (ha : 0 < a) (hW : 0 ≤ W) (mass : ∀ h, (∫⁻ z, f (h, z) ∂clockBase M) ≤ 1)
    (short :
      ∀ h, (∫⁻ z, f (h, z) * smallTime (a / 2) z ∂clockBase M) ≤ ENNReal.ofReal (1 / 2))
    (p : Marked M → ℝ≥0∞) (mp : Measurable p)
    (pm : (∫⁻ z, (z.2 : ℝ≥0∞) * p z ∂clockBase M) = 1) (ξ : Measure Fraction)
    [IsProbabilityMeasure ξ] (color : M → Bool) (n : ℕ) :
    initial ((clockBase M).prod ξ) (fun r => (r.1.2 : ℝ≥0∞)) (fun r => p r.1) (origin color)
        (count (clockBase M) f (advance color) Prod.fst W n) ≤
      ENNReal.ofReal (2 + 4 * W / a) := by
  let : Fintype M := Fintype.ofFinite M
  let C := ENNReal.ofReal (2 + 4 * W / a)
  calc
    _ ≤ ∫⁻ r : Marked M × Fraction, ((r.1.2 : ℝ≥0∞) * p r.1) * C ∂(clockBase M).prod ξ := by
      apply lintegral_mono; intro r;
      exact
        mul_le_mul_right
          ((reached_count mf ha mass short color W n _).trans
            (origin_credit a W ha hW color r))
          _
    _ = _ := by
      rw [lintegral_mul_const (f := fun r : Marked M × Fraction => (r.1.2 : ℝ≥0∞) * p r.1) C
          (((by fun_prop : Measurable (fun r : Marked M × Fraction => (r.1.2 : ℝ≥0∞)))).mul
            (mp.comp measurable_fst)),
        fraction_error (clockBase M) ξ (fun z : Marked M => (z.2 : ℝ≥0∞)) p (by fun_prop) mp,
        pm, one_mul]
omit [Fintype M] [MeasurableSingletonClass M] in
theorem full_movie_mass [Finite M] {f : Tape M × Marked M → ℝ≥0∞} (mf : Measurable f)
    {a W : ℝ} (ha : 0 < a) (mass : ∀ h, (∫⁻ z, f (h, z) ∂clockBase M) = 1)
    (short :
      ∀ h, (∫⁻ z, f (h, z) * smallTime (a / 2) z ∂clockBase M) ≤ ENNReal.ofReal (1 / 2))
    (p : Marked M → ℝ≥0∞) (mp : Measurable p)
    (pm : (∫⁻ z, (z.2 : ℝ≥0∞) * p z ∂clockBase M) = 1) (ξ : Measure Fraction)
    [IsProbabilityMeasure ξ] (color : M → Bool) (hc : Measurable color) :
    movieEvent (clockBase M) ξ (clockBase M) color p f W univ = 1 := by
  let : Fintype M := Fintype.ofFinite M
  let μ := clockBase M
  let v := value μ f (advance color) Prod.fst W (1 : Tape M → ℝ≥0∞)
  have hv n : Measurable (v n) :=
    value_meas μ W mf (advance_meas color hc) measurable_fst measurable_const n
  have tot (h : Tape M) : (⨆ n, v n h) = 1 := by
    apply
      stopped_total μ mf (advance_meas color hc) measurable_fst mass W h (C := credit W h.1 a)
    · unfold credit; split <;> simp
    · exact fun n => reached_count mf ha (fun x => (mass x).le) short color W n h
  have hm := origin_meas color hc
  unfold movieEvent; simp only [preimage_univ, indicator_univ]; unfold initial
  change
    (⨆ n,
        ∫⁻ r : Marked M × Fraction,
          ((r.1.2 : ℝ≥0∞) * p r.1) * v n (origin color r) ∂(clockBase M).prod ξ) =
      1
  rw [←
    lintegral_iSup (f := fun n (r : Marked M × Fraction) =>
      ((r.1.2 : ℝ≥0∞) * p r.1) * v n (origin color r))
      (fun n =>
        (by fun_prop : Measurable (fun r : Marked M × Fraction => (r.1.2 : ℝ≥0∞) * p r.1)).mul
          ((hv n).comp hm))
      (monotone_nat_of_le_succ (fun n r => mul_le_mul_right (value_mono _ _ _ _ _ _ n _) _))]
  simp_rw [← ENNReal.mul_iSup, tot, mul_one];
  exact
    (fraction_error (clockBase M) ξ (fun z : Marked M => (z.2 : ℝ≥0∞)) p (by fun_prop)
          mp).trans
      pm
end A62U12.Bridge
