/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Translated overlaps of planar sets -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Interval

namespace Carbery.Overlap

/-- The closed unit interval used for the coordinate integrals. -/
abbrev unit : Set ℝ := Icc 0 1
/-- The product of the two closed unit intervals. -/
abbrev square : Set (ℝ × ℝ) := unit ×ˢ unit

/-- The intersection with the translate by minus the specified vertical displacement. -/
def B (E : Set (ℝ × ℝ)) (t : ℝ) := {p | p ∈ E ∧ (p.1, p.2 + t) ∈ E}
/-- The area of the overlap after a vertical displacement of size `t`. -/
def beta (E : Set (ℝ × ℝ)) (t : ℝ) : ℝ := volume.real (B E t)
/-- The length of the vertical section at coordinate `x`. -/
def sec (E : Set (ℝ × ℝ)) (x : ℝ) : ℝ := volume.real (Prod.mk x ⁻¹' E)
/-- Every supported four-corner configuration has area bounded above by the cap. -/
def cap (E : Set (ℝ × ℝ)) (A : ℝ) : Prop :=
  ∀ x x' y y' : ℝ, {(x, y), (x', y), (x', y'), (x, y')} ⊆ E →
    |x - x'| * |y - y'| ≤ A

private def tube (E : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.1 ∈ E ∧ (z.1.1, z.1.2 + z.2) ∈ E}

private theorem tube_meas {E : Set (ℝ × ℝ)} (h : MeasurableSet E) : MeasurableSet (tube E) :=
  (h.preimage measurable_fst).inter (h.preimage (by fun_prop))

theorem meas_B {E : Set (ℝ × ℝ)} (h : MeasurableSet E) (t : ℝ) : MeasurableSet (B E t) :=
  h.inter (h.preimage (by fun_prop))

theorem measurable_beta {E : Set (ℝ × ℝ)} (h : MeasurableSet E) : Measurable (beta E) :=
  (measurable_measure_prodMk_right (μ := volume) (tube_meas h)).ennreal_toReal

theorem nonneg (E : Set (ℝ × ℝ)) (t : ℝ) : 0 ≤ beta E t := ENNReal.toReal_nonneg

private theorem square_fin : volume square ≠ ∞ := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp [unit]) (by simp [unit])

private theorem set_fin {E : Set (ℝ × ℝ)} (hs : E ⊆ square) : volume E ≠ ∞ :=
  ((measure_mono hs).trans_lt square_fin.lt_top).ne

theorem beta_le {E : Set (ℝ × ℝ)} (hs : E ⊆ square) (t : ℝ) :
    beta E t ≤ volume.real E :=
  measureReal_mono (fun _ h ↦ h.1) (set_fin hs)

theorem integrable_beta {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hs : E ⊆ square)
    (a b : ℝ) : IntervalIntegrable (beta E) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := volume.real E) (by simp [uIoc] : volume (uIoc a b) ≠ ∞)).mono'
    (measurable_beta hE).aestronglyMeasurable ?_
  exact ae_of_all _ fun t ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg E t)] using beta_le hs t

private theorem sliceL {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure Y)]
    {S : Set (X × Y)} (hS : MeasurableSet S) (hf : ∀ x, volume (Prod.mk x ⁻¹' S) ≠ ∞) :
    (∫ x, volume.real (Prod.mk x ⁻¹' S)) = volume.real S := by
  simp only [measureReal_def, Measure.volume_eq_prod X Y, Measure.prod_apply hS]
  exact integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (ae_of_all _ fun x ↦ (hf x).lt_top)

private theorem sliceR {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {S : Set (X × Y)} (hS : MeasurableSet S) (hf : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹' S) ≠ ∞) :
    (∫ y, volume.real ((fun x ↦ (x, y)) ⁻¹' S)) = volume.real S := by
  simp only [measureReal_def, Measure.volume_eq_prod X Y, Measure.prod_apply_symm hS]
  exact integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
    (ae_of_all _ fun y ↦ (hf y).lt_top)

private theorem slice_sub {E : Set (ℝ × ℝ)} (hs : E ⊆ square) (x : ℝ) :
    Prod.mk x ⁻¹' E ⊆ unit := fun _ h ↦ (hs h).2

private theorem sec_fin {E : Set (ℝ × ℝ)} (hs : E ⊆ square) (x : ℝ) :
    volume (Prod.mk x ⁻¹' E) ≠ ∞ := ((measure_mono (slice_sub hs x)).trans_lt (by simp [unit])).ne

private theorem sec_bound {E : Set (ℝ × ℝ)} (hs : E ⊆ square) (x : ℝ) : sec E x ≤ 1 := by
  have h := measureReal_mono (μ := volume) (slice_sub hs x) (by simp [unit])
  simpa [sec, unit] using h

private theorem sec_off {E : Set (ℝ × ℝ)} (hs : E ⊆ square) {x : ℝ} (hx : x ∉ unit) :
    sec E x = 0 := by
  have e : Prod.mk x ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy ↦ hx (hs hy).1)
  simp [sec, e]

private theorem tube_slice {E : Set (ℝ × ℝ)} (p : ℝ × ℝ) :
    volume.real (Prod.mk p ⁻¹' tube E) = E.indicator (fun p ↦ sec E p.1) p := by
  classical
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp]
    have e : Prod.mk p ⁻¹' tube E = (fun t ↦ p.2 + t) ⁻¹' (Prod.mk p.1 ⁻¹' E) :=
      ext fun _ ↦ and_iff_right hp
    simp [e, sec, measureReal_def]
  · have e : Prod.mk p ⁻¹' tube E = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ ht ↦ hp ht.1)
    simp [e, hp]

private theorem tube_fin {E : Set (ℝ × ℝ)} (hs : E ⊆ square) (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' tube E) ≠ ∞ := by
  refine ((measure_mono (show Prod.mk p ⁻¹' tube E ⊆ (fun t ↦ p.2 + t) ⁻¹' unit from
    fun _ h ↦ (hs h.2).2)).trans_lt ?_).ne
  simp [unit]

/-- The full-line overlap integral equals the second moment of the vertical sections. -/
theorem fubini {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hs : E ⊆ square) :
    (∫ t, beta E t) = ∫ x, (sec E x) ^ 2 := by
  classical
  have h₁ := sliceR (tube_meas hE) (fun t ↦ set_fin (fun _ h ↦ hs h.1 : B E t ⊆ square))
  have h₂ := sliceL (tube_meas hE) (tube_fin hs)
  change (∫ t, beta E t) = _ at h₁
  rw [h₁, ← h₂]
  simp_rw [tube_slice]
  have hm : Measurable (sec E) := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hi : Integrable (E.indicator (fun p : ℝ × ℝ ↦ sec E p.1)) := by
    rw [integrable_indicator_iff hE]
    exact (integrableOn_const (C := (1 : ℝ)) (set_fin hs)).mono'
      (hm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        change ‖sec E p.1‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sec E p.1 from ENNReal.toReal_nonneg)]
        exact sec_bound hs p.1)
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  have es (y : ℝ) : E.indicator (fun p : ℝ × ℝ ↦ sec E p.1) (x, y) =
      (Prod.mk x ⁻¹' E).indicator (fun _ ↦ sec E x) y := by
    by_cases h : (x, y) ∈ E <;> simp [h, Set.indicator, Set.mem_preimage]
  simp_rw [es]
  rw [integral_indicator_const _ (measurable_prodMk_left hE)]
  simp [sec, sq, smul_eq_mul]

private theorem beta_even {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hs : E ⊆ square)
    (t : ℝ) : beta E (-t) = beta E t := by
  have fin (s x : ℝ) := sec_fin (E := B E s) (fun _ h ↦ hs h.1) x
  unfold beta
  rw [← sliceL (meas_B hE _) (fin _), ← sliceL (meas_B hE _) (fin _)]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have eq : Prod.mk x ⁻¹' B E (-t) = (fun y ↦ -t + y) ⁻¹' (Prod.mk x ⁻¹' B E t) := by
    ext y
    change (((x, y) ∈ E ∧ (x, y + -t) ∈ E) ↔ (((x, -t + y) ∈ E) ∧ (x, (-t + y) + t) ∈ E))
    rw [show (-t + y) + t = y by ring, add_comm (-t) y, and_comm]
  rw [measureReal_def, eq, measure_preimage_add]
  rfl

private theorem beta_off {E : Set (ℝ × ℝ)} (hs : E ⊆ square) {t : ℝ} (ht : t ∉ Icc (-1) 1) :
    beta E t = 0 := by
  have he : B E t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ht ?_
    obtain ⟨hy₁, hy₂⟩ := (hs hp.1).2
    obtain ⟨hz₁, hz₂⟩ := (hs hp.2).2
    constructor <;> dsimp at * <;> linarith
  simp [beta, he]

/-- The identity in the paper, including the factor two from positive differences. -/
theorem overlap_identity {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hs : E ⊆ square) :
    2 * (∫ t in 0..1, beta E t) = ∫ x in unit, (sec E x) ^ 2 := by
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (beta E)
  simp only [beta_even hE hs, neg_zero] at e
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := unit)
    (fun x hx ↦ by simp [sec_off hs hx])]
  rw [← fubini hE hs, ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ beta_off hs hx),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable_beta hE hs (-1) 0)
      (integrable_beta hE hs 0 1), ← e, two_mul]

theorem first {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hs : E ⊆ square) :
    (volume.real E) ^ 2 ≤ 2 * ∫ t in 0..1, beta E t := by
  rw [overlap_identity hE hs]
  let f := sec E
  let a := volume.real E
  have hf : Measurable f := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hi : IntegrableOn f unit := (integrableOn_const (C := (1 : ℝ)) (by simp [unit])).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖sec E x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sec E x from ENNReal.toReal_nonneg)]
      exact sec_bound hs x)
  have hi₂ : IntegrableOn (fun x ↦ (f x) ^ 2) unit := by
    simpa only [sq, IntegrableOn] using
      hi.bdd_mul (c := 1) hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖sec E x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sec E x from ENNReal.toReal_nonneg)]
      exact sec_bound hs x)
  have hmass : (∫ x in unit, f x) = a :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦ sec_off hs hx)).trans
      (sliceL hE (sec_fin hs))
  have hin : (∫ x in unit, 2 * a * f x - a ^ 2) ≤ ∫ x in unit, (f x) ^ 2 :=
    integral_mono ((hi.const_mul _).sub (integrableOn_const (by simp [unit]))) hi₂
      (fun x ↦ by nlinarith [sq_nonneg (f x - a)])
  rw [integral_sub (hi.const_mul _) (integrableOn_const (by simp [unit])),
    integral_const_mul, hmass, setIntegral_const] at hin
  simpa [unit, a, f, smul_eq_mul, two_mul, add_mul, sq] using hin

/-- At any fixed height two points of a translated overlap span a rectangle in E. -/
theorem horizontal_dist {E : Set (ℝ × ℝ)} {A t x x' y : ℝ}
    (hc : cap E A) (ht : 0 < t) (hp : (x, y) ∈ B E t) (hp' : (x', y) ∈ B E t) :
    |x - x'| ≤ A / t := by
  apply (le_div_iff₀ ht).2
  have h := hc x x' y (y + t) (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hp.1, hp'.1, hp'.2, hp.2])
  simpa [show y - (y + t) = -t by ring, abs_of_pos ht] using h

theorem pointwise {E : Set (ℝ × ℝ)} {A : ℝ} (hE : MeasurableSet E) (hs : E ⊆ square)
    (hA : 0 ≤ A) (hc : cap E A) {t : ℝ} (ht : 0 < t) : beta E t ≤ A / t := by
  let S (y : ℝ) := (fun x ↦ (x, y)) ⁻¹' B E t
  have inside (y : ℝ) : S y ⊆ unit := fun x hx ↦ (hs hx.1).1
  have fin (y : ℝ) : volume (S y) ≠ ∞ := ((measure_mono (inside y)).trans_lt (by simp [unit])).ne
  have bound (y : ℝ) : volume.real (S y) ≤ A / t := by
    have he : volume (S y) ≤ ENNReal.ofReal (A / t) :=
      (Real.volume_le_diam _).trans (Metric.ediam_le (by
      intro x hx x' hx'
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (horizontal_dist hc ht hx hx')))
    simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg hA ht.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hm : Measurable (fun y ↦ volume.real (S y)) :=
    (measurable_measure_prodMk_right (meas_B hE t)).ennreal_toReal
  have hi : IntegrableOn (fun y ↦ volume.real (S y)) unit :=
    (integrableOn_const (C := A / t) (by simp [unit])).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        change ‖volume.real (S y)‖ ≤ A / t
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ volume.real (S y) from ENNReal.toReal_nonneg)]
        exact bound y)
  calc
    beta E t = ∫ y, volume.real (S y) := (sliceR (meas_B hE t) fin).symm
    _ = ∫ y in unit, volume.real (S y) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      have e : S y = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h ↦ hy (hs h.1).2
      simp [e])).symm
    _ ≤ ∫ _ in unit, A / t := integral_mono hi (integrableOn_const (by simp [unit])) bound
    _ = _ := by simp [unit]

end Carbery.Overlap
