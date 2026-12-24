/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B320.SameClock
public import LeanPool.BinaryMovieApproximation.U12B213.ProxyMovie
public import LeanPool.BinaryMovieApproximation.U12B232.BorelLift
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Measurable endpoint clamps for literal native films, and transfer
of the genuine CP64 comparison to bounded tests on regular films. -/

@[expose] public section
namespace U12B321
open Set Filter Function MeasureTheory A62U12.Path U12B206 U12B213 U12B229 U12B232
  U12B303 U12B316 U12B320
open A62U12.Ideal (epochLaw rivalSkeleton)
open scoped Topology ENNReal NNReal
noncomputable section



/-- Use the native time-change metric for films in the path-law argument. -/
local instance : MetricSpace Film := nativeMetric
/-- Use the native metric topology for films in the path-law argument. -/
local instance : TopologicalSpace Film := nativeTopology
local instance : OpensMeasurableSpace Film := ⟨borel_le_coordinate⟩

/-- The actual [a,b] restriction, with constant extensions preserving
both endpoint observations. No extension of arbitrary functions to a
regular film is assumed. -/
def physicalClamp (a b : ℝ) (ab : a ≤ b) (f : Film) : Film :=
  timeShift (-a) (clipRegular (b-a) (sub_nonneg.mpr ab) (timeShift a f))

theorem physical_clamp_meas (a b : ℝ) (ab : a ≤ b) : Measurable (physicalClamp a b ab) :=
  (timeShift_meas _).comp ((clipRegular_measurable _ _).comp (timeShift_meas _))

private theorem physical_clamp_inside (a b : ℝ) (ab : a ≤ b) (f : Film) {t : ℝ} (ht : t ∈ Icc a b) :
    (physicalClamp a b ab f).val t=f.val t := by
  change f.val (capTime (b-a) (t+ -a)+a)=_
  rw [cap_inside_id ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  have eq : t + -a + a = t := by ring
  rw [eq]

/-- Endpoint clamps preserve every film uniformly in the exact whole-line
compressed metric, with only the physical tail weight as the error. -/
theorem clamp_metric_bound (a b d : ℝ) (ab : a ≤ b) (d0 : 0 ≤ d)
    (tail : ∀ t ∉ Icc a b, weight t ≤ d) (f : Film) :
    nativeDist f (physicalClamp a b ab f)≤d := by
  apply (nativeDist_le_clock _ _ (OrderIso.refl ℝ)).trans
  apply clockSize_le
  intro t
  change max |χ t-χ t| |shade (physicalClamp a b ab f) t-shade f t|≤d
  rw [sub_self,_root_.abs_zero]
  apply max_le d0
  by_cases ht : t∈Icc a b
  · simp only [shade,physical_clamp_inside a b ab f ht,sub_self,_root_.abs_zero]
    exact d0
  · exact (shade_diff_fixed_time f _ t).trans (tail t ht)

private theorem clip_by_observation (T : ℝ) (T0 : 0 ≤ T) (f : Film) :
    (extendWindow T T0 ∘ observeWindow T) f=(clipRegular T T0 f).val := rfl

/-- The exact same-clock TV estimate transports from the window's
coordinate sigma algebra to regular endpoint-clamped native films.
This includes their actual canonical local-J1 Borel events by CP58. -/
theorem dyadic_clipped_event_error (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (j : ℕ) (P : Measure (ℝ → ApproxWord k c hc j)) (Q : Measure (RegularPath
        (ApproxWord k c hc j)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (wordTapeSkeleton k c hc (approximationLength j)
      (approximation_step_pos j) (approximation_step_le_one j)) P)
    (lq : hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) (Q.map Subtype.val))
    {T : ℝ} (T0 : 0 < T) {E : Set Film} (mE : MeasurableSet E) :
    let h := approximationStep j
    let V := idealGrid k c hc h
    let p := epochLaw (T/h).toNNReal
    |((Q.map (colorFilm (approxLabel k c hc j))).map (clipRegular T T0.le)).real E -
      ((V.prod p).map (playbackLine T)).real E| ≤ 2*T*h := by
  dsimp only
  let V := idealGrid k c hc (approximationStep j)
  let p := epochLaw (T/approximationStep j).toNNReal
  let U := V.prod p
  let W := observeWindow T
  let G := extendWindow T T0.le
  let D := colorFilm (approxLabel k c hc j)
  obtain ⟨E',mE',er⟩ := mE
  let S := G ⁻¹' E'
  have mS : MeasurableSet S := extendWindow_measurable T _ mE'
  change |((Q.map D).map (clipRegular T T0.le)).real E -
    (U.map (playbackLine T)).real E|≤_
  let R (f : RegularPath (ApproxWord k c hc j)) (t : Icc 0 T) :=
    approxLabel k c hc j (f.val t)
  have mR : Measurable R := by
    change Measurable (observeWindow T ∘ colorFilm (approxLabel k c hc j))
    exact (observeWindow_measurable T).comp (colorFilm_measurable _)
  have l : ((Q.map D).map (clipRegular T T0.le)).real E=(Q.map R).real S := by
    rw [←er]
    unfold Measure.real
    have mF : MeasurableSet (Subtype.val ⁻¹' E' : Set Film) := measurable_subtype_coe mE'
    rw [Measure.map_apply (clipRegular_measurable T _) mF,
      Measure.map_apply (colorFilm_measurable _) (clipRegular_measurable T _
        mF),Measure.map_apply mR mS]
    rfl
  have r : (U.map (playbackLine T)).real E=(U.map (targetEpochFilm T)).real S := by
    rw [←er]
    unfold Measure.real
    rw [Measure.map_apply (playbackLine_measurable T) (measurable_subtype_coe mE'),
      Measure.map_apply (target_epoch_film_meas T) mS]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=V) (ν:=p)).ae
      (U12B136.strict_epoch_ae T0 _)] with z good
    change ((playbackLine T z).val∈E') ↔ (G (targetEpochFilm T z)∈E')
    rw [playback_window_extends T0.le z good]; rfl
  rw [l,r]
  exact dyadic_same_clock_event_error k c hc j P Q lp lq T0 mS

/-- Total variation on all events controls integrals of genuinely
bounded measurable tests; apply the real layer cake on the finite
height interval, not continuity of time evaluations. -/
theorem event_tv_bounded_tests {S : Type*} [MeasurableSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d B : ℝ}
    (B0 : 0 ≤ B) (ev : ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ d)
    (g : S → ℝ) (mg : Measurable g) (bd : ∀ x, |g x| ≤ B) :
    |(∫ x,g x ∂μ)-(∫ x,g x ∂ν)|≤2*B*d := by
  let F (x : S) := g x+B
  have f0 (x) : 0≤F x := by dsimp [F]; linarith [(abs_le.mp (bd x)).1]
  have f1 (x) : F x≤2*B := by dsimp [F]; linarith [(abs_le.mp (bd x)).2]
  have mF : Measurable F := mg.add_const _
  have fi (p : Measure S) [IsProbabilityMeasure p] : Integrable F p :=
    Integrable.mono' (integrable_const (2*B)) mF.aestronglyMeasurable
      (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (f0 x)]; exact f1 x))
  have ig (p : Measure S) [IsProbabilityMeasure p] : Integrable g p :=
    Integrable.mono' (integrable_const B) mg.aestronglyMeasurable
      (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using bd x))
  have shift (p : Measure S) [IsProbabilityMeasure p] :
      (∫ x,F x ∂p)=(∫ x,g x ∂p)+B := by
    dsimp [F]
    rw [integral_add (ig p) (integrable_const B),integral_const,probReal_univ,one_smul]
  have E (t : ℝ) : MeasurableSet {x | t≤F x} := measurableSet_le measurable_const mF
  let m : Measure ℝ := volume.restrict (Ioc 0 (2*B))
  have vm : m.real univ=2*B := by
    simp [m,Measure.real,Real.volume_Ioc,B0]
  have hp (p : Measure S) [IsProbabilityMeasure p] :
      Integrable (fun t : ℝ=>p.real {x | t≤F x}) m := by
    have mono : Antitone (fun t : ℝ=>p.real {x | t≤F x}) := by
      intro x y xy
      exact measureReal_mono fun z hz=>xy.trans hz
    refine Integrable.mono' (integrable_const (1:ℝ)) mono.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun t=>by
      change ‖p.real {x | t≤F x}‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have layer (p : Measure S) [IsProbabilityMeasure p] :
      (∫ x,F x ∂p)=∫ t,p.real {x | t≤F x} ∂m :=
    (fi p).integral_eq_integral_Ioc_meas_le (Eventually.of_forall f0) (Eventually.of_forall f1)
  have same : (∫ x,g x ∂μ)-(∫ x,g x ∂ν)=(∫ x,F x ∂μ)-(∫ x,F x ∂ν) := by
    rw [shift,shift]; ring
  rw [same,layer,layer,←integral_sub (hp μ) (hp ν)]
  apply abs_integral_le_integral_abs.trans
  calc
    _≤∫ _ : ℝ,d ∂m := integral_mono ((hp μ).sub (hp ν)).abs (integrable_const d)
      (fun t=>ev _ (E t))
    _=2*B*d := by rw [integral_const,vm,smul_eq_mul]

end
end U12B321
