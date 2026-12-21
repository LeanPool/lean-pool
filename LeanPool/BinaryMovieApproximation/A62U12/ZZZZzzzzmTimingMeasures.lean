/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzlSplitMovie
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzkSlabNative

/-! Supports the binary-movie formalization, beginning with `clockSlice`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped NNReal ENNReal
/-- Time measure on the closed window with the supplied real density. -/
def clockSlice (T : ℝ) (f : ℝ → ℝ) := (volume.restrict (Icc 0 T)).withDensity
    (fun t => ENNReal.ofReal (f t))
instance clockSlice_sfinite (T : ℝ) (f : ℝ → ℝ) : SFinite
    (clockSlice T f) := by unfold clockSlice;infer_instance
theorem moving_cont {g : ℝ → ℝ} (cg : Continuous g) (u v : ℝ) :
    Continuous (fun p => ∫ a in (u - p)..(v - p), g a) := by
  have eq (p : ℝ) :
    (∫ a in (u - p)..(v - p), g a) = (∫ a in 0..(v - p), g a) - (∫ a in 0..(u - p), g a) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (cg.intervalIntegrable 0 (u - p)) (cg.intervalIntegrable (u - p) (v - p)) (μ :=
        volume)]
  simp_rw [eq];
  have c :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b => cg.intervalIntegrable a b)
      0
  exact
    (c.comp (continuous_const.sub continuous_id)).sub
      (c.comp (continuous_const.sub continuous_id))
theorem product_strip {f g : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (cf : Continuous f)
    (cg : Continuous g) (nf : ∀ t, 0 ≤ t → 0 ≤ f t) (ng : ∀ t, 0 ≤ t → 0 ≤ g t) :
    ((clockSlice u f).prod (clockSlice v g)) (diagonalStrip u v) =
      ENNReal.ofReal (∫ p in 0..u, f p * (∫ a in (u - p)..(v - p), g a)) := by
  let F (p : ℝ) := ∫ a in (u - p)..(v - p), g a
  have sectionEq (p : ℝ) (hp : p ∈ Icc 0 u) :
    Prod.mk p ⁻¹' diagonalStrip u v = Ioc (u - p) (v - p) := by
    ext a;
    change (p ∈ Icc 0 u ∧ a ∈ Icc 0 v ∧ a ∈ Ioc (u - p) (v - p)) ↔ a ∈ Ioc (u - p) (v - p)
    constructor
    · exact fun h => h.2.2
    intro h; exact ⟨hp, ⟨by linarith [hp.2, h.1], by linarith [hp.1, h.2]⟩, h⟩
  have sec (p : ℝ) (hp : p ∈ Icc 0 u) :
    clockSlice v g (Prod.mk p ⁻¹' diagonalStrip u v) = ENNReal.ofReal (F p) := by
    have lr : u - p ≤ v - p := by linarith
    have subset : Ioc (u - p) (v - p) ⊆ Icc 0 v := fun a h =>
      ⟨by linarith [h.1, hp.2], by linarith [h.2, hp.1]⟩
    rw [sectionEq p hp, clockSlice, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict_of_subset subset]
    unfold F;
    rw [intervalIntegral.integral_of_le lr,
      ofReal_integral_eq_lintegral_ofReal (cg.intervalIntegrable _ _).1]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (u - p) (v - p))
        measurableSet_Ioc] with
      a ha
    exact ng a (subset ha).1
  rw [Measure.prod_apply (diagonalStrip_meas ..)]
  change
    (∫⁻ p,
        (clockSlice v g)
          (Prod.mk p ⁻¹' diagonalStrip u v) ∂(volume.restrict (Icc 0 u)).withDensity _) =
      _
  rw [lintegral_withDensity_eq_lintegral_mul _ cf.measurable.ennreal_ofReal
      (measurable_measure_prodMk_left (diagonalStrip_meas ..))]
  have rp : (volume.restrict (Icc 0 u) : Measure ℝ) = volume.restrict (Ioc 0 u) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [rp, intervalIntegral.integral_of_le hu,
    ofReal_integral_eq_lintegral_ofReal (f := fun p => f p * F p)
      ((cf.mul (moving_cont cg u v)).intervalIntegrable _ _).1]
  · apply setLIntegral_congr_fun measurableSet_Ioc; intro p hp
    change
      ENNReal.ofReal (f p) * (clockSlice v g) (Prod.mk p ⁻¹' diagonalStrip u v) =
        ENNReal.ofReal (f p * F p)
    rw [sec p ⟨hp.1.le, hp.2⟩, ENNReal.ofReal_mul (nf _ hp.1.le)]
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 u) measurableSet_Ioc] with p hp
    apply mul_nonneg (nf _ hp.1.le); apply intervalIntegral.integral_nonneg (by linarith);
    intro t ht
    exact ng t (by linarith [hp.2, ht.1])
/-- Restrict to movies passing both flanks, push to split times and restrict to their bounding
rectangle. -/
def filteredTimes (P : Measure Film) (k : ℕ) (u v z L R : ℝ) (J : Set ℝ≥0) :=
  let gate:=backFilm ⁻¹' leftRead k u v z L J ∩ rightRead k u v z R J
  ((P.restrict gate).map (splitTime L R)).restrict (Icc 0 u ×ˢ Icc 0 v)
theorem measured_halves (P : Measure Film) (k u v z L R) {J} (mJ : MeasurableSet J) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (P.map (readWindow id (-L) (L+R))) (windowTest k u v z L R
      J)=filteredTimes P k u v z L R J (diagonalStrip u v) := by
  rw [Measure.map_apply (readWindow_meas ..) (windowTest_meas _ _ _ _ _ _
    mJ),window_preimage _ _ _ _ _ _ _ hL hR,
    filteredTimes,Measure.restrict_apply (diagonalStrip_meas ..)]
  have sub : diagonalStrip u v⊆Icc 0 u ×ˢ Icc 0 v:=fun _ h => ⟨h.1,h.2.1⟩
  rw [inter_eq_left.mpr sub,Measure.map_apply (splitTime_meas ..) (diagonalStrip_meas ..),
    Measure.restrict_apply ((diagonalStrip_meas ..).preimage (splitTime_meas ..))]
  congr 1;ext f;rw [directed_halves _ _ _ _ _ _ _ hL hR];change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _;tauto
end A62U12.Ideal
