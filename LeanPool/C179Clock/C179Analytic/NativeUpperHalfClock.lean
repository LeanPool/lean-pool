/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.QuadraticClockSameMeasurement
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! # Native Upper Half Clock

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.NativeUpperHalfClock
open Set Filter Topology Matrix MeasureTheory MeasureTheory.Measure
  RecurrenceCountableAtlas FourHostOriginalFitSections QuadraticClockSameMeasurement
open scoped UpperHalfPlane MatrixGroups

/-- Form a complex coordinate from a designated real part and imaginary part. -/
@[expose] def raw (i j : Fin 4) (w : Coord 4) : ℂ := (w i : ℂ) + (w j : ℂ)*Complex.I
/-- Interpret two real coordinates as a point of the upper half-plane. -/
@[expose] def point (i j : Fin 4) (w : Coord 4) (h : 0 < w j) : ℍ :=
  ⟨raw i j w, by simpa [raw] using h⟩

/-- Positivity of the imaginary coordinates of both ports. -/
@[expose] def positive (w : Coord 4) : Prop := 0 < w 1 ∧ 0 < w 3

/-- First two coordinates are the source lift, last two the receiver lift.
The totalization outside the positive chart is unused. -/
@[expose] def nativeDist (g : PGL(2, ℝ)) (w : Coord 4) : ℝ := by
  classical
  exact if h : positive w then dist (point 0 1 w h.1) (g • point 2 3 w h.2) else 0

/-- Port coordinates with positive heights and nonzero distances for all thirteen labels. -/
@[expose] def nativeDomain (g : Fin 13 → PGL(2, ℝ)) : Set (Coord 4) :=
  {w | positive w ∧ ∀ j, 0 < nativeDist (g j) w}

private theorem proj_a (k : Fin 4) (w : Coord 4) : AnalyticAt ℝ (fun z : Coord 4 => z k) w :=
  (ContinuousLinearMap.proj (R := ℝ) k : Coord 4 →L[ℝ] ℝ).analyticAt w

private theorem positive_event {w : Coord 4} (hw : positive w) : ∀ᶠ z in 𝓝 w, positive z := by
  have h1 : ∀ᶠ z in 𝓝 w, 0 < z 1 := (proj_a 1 w).continuousAt (lt_mem_nhds hw.1)
  have h3 : ∀ᶠ z in 𝓝 w, 0 < z 3 := (proj_a 3 w).continuousAt (lt_mem_nhds hw.2)
  exact h1.and h3

private theorem raw_a (i j : Fin 4) (w : Coord 4) : AnalyticAt ℝ (raw i j) w :=
  ((Complex.ofRealCLM.analyticAt _).comp (proj_a i w)).add
    (((Complex.ofRealCLM.analyticAt _).comp (proj_a j w)).mul analyticAt_const)

private def moved (A : GL (Fin 2) ℝ) (w : Coord 4) : ℂ :=
  UpperHalfPlane.σ A (UpperHalfPlane.num A (raw 2 3 w) / UpperHalfPlane.denom A (raw 2 3 w))
private def metricC (A : GL (Fin 2) ℝ) (w : Coord 4) : ℝ :=
  ((w 0 - (moved A w).re)^2 + (w 1)^2 + (moved A w).im^2) / (2*w 1*(moved A w).im)

private theorem moved_eq (A : GL (Fin 2) ℝ) {w : Coord 4} (h : positive w) :
    moved A w = ((A • point 2 3 w h.2 : ℍ) : ℂ) := rfl

private theorem metric_eq (A : GL (Fin 2) ℝ) {w : Coord 4} (h : positive w) :
    metricC A w = Real.cosh (nativeDist (.mk A) w) := by
  rw [nativeDist,dite_eq_left h,UpperHalfPlane.pglMk_smul,UpperHalfPlane.cosh_dist']
  have hr : (point 0 1 w h.1).re = w 0 := by change (raw 0 1 w).re = w 0; simp [raw]
  have hi : (point 0 1 w h.1).im = w 1 := by change (raw 0 1 w).im = w 1; simp [raw]
  rw [metricC,moved_eq A h,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,hr,hi]

private theorem moved_a (A : GL (Fin 2) ℝ) {w : Coord 4} (h : positive w) :
    AnalyticAt ℝ (moved A) w := by
  have a := raw_a 2 3 w
  have hn : AnalyticAt ℝ (fun t => UpperHalfPlane.num A (raw 2 3 t)) w :=
    (analyticAt_const.mul a).add analyticAt_const
  have hd : AnalyticAt ℝ (fun t => UpperHalfPlane.denom A (raw 2 3 t)) w :=
    (analyticAt_const.mul a).add analyticAt_const
  exact ((UpperHalfPlane.σ A).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (hn.div hd (UpperHalfPlane.denom_ne_zero A (point 2 3 w h.2)))

private theorem metric_a (A : GL (Fin 2) ℝ) {w : Coord 4} (h : positive w) :
    AnalyticAt ℝ (metricC A) w := by
  have ha := moved_a A h
  have hr := (Complex.reCLM.analyticAt _).comp ha
  have hi := (Complex.imCLM.analyticAt _).comp ha
  have hp : 0 < (moved A w).im := (A • point 2 3 w h.2 : ℍ).im_pos
  exact ((((proj_a 0 w).sub hr).pow 2).add ((proj_a 1 w).pow 2) |>.add (hi.pow 2)).div
    ((analyticAt_const.mul (proj_a 1 w)).mul hi)
    (by change 2 * w 1 * (moved A w).im ≠ 0; exact (mul_pos (mul_pos two_pos h.1) hp).ne')

/-- Both determinant signs; all nonzero actual Poincare distances, not a
hypothesis supplying analytic host lengths. -/
theorem native_dist_analytic (g : PGL(2, ℝ)) {w : Coord 4} (h : positive w)
    (hx : 0 < nativeDist g w) : AnalyticAt ℝ (nativeDist g) w := by
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  have hc : metricC A w ∈ Ioi 1 := by
    change 1 < metricC A w
    rw [metric_eq A h]; exact Real.one_lt_cosh.mpr hx.ne'
  apply ((Real.analyticAt_arcosh hc).comp (metric_a A h)).congr
  filter_upwards [positive_event h] with z hz
  change Real.arcosh (metricC A z) = nativeDist (.mk A) z
  rw [metric_eq A hz, Real.arcosh_cosh]
  rw [nativeDist,dite_eq_left hz]
  exact dist_nonneg

theorem native_domain_open (g : Fin 13 → PGL(2, ℝ)) : IsOpen (nativeDomain g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  exact (positive_event hw.1).and (eventually_all.mpr fun j =>
    (native_dist_analytic (g j) hw.1 (hw.2 j)).continuousAt (lt_mem_nhds (hw.2 j)))

/-- All thirteen measured lengths at the original point and all ten cosh
recurrences along its four-coordinate local section. -/
@[expose] def sameFit (X : Fin 13 → Coord 4 → ℝ) (v : Coord 8) (y : Fin 13 → ℝ) : Prop :=
  ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host v ∈ B ∧
    AnalyticOnNhd ℝ σ B ∧ σ (host v) = v ∧ (∀ j, len X j (σ (host v)) = y j) ∧
    ∀ u ∈ B, host (σ u) = u ∧ (∀ j, 0 < disc X j (σ u)) ∧
      (∀ j, let l := len X j (σ u); l + (σ u) 7*l^2 = rhs X j (σ u)) ∧
      let Y := fun j => val13 X j (σ u)
      0 < middle Y 0 ∧ ∀ j, outer Y j = (outer Y 0 / middle Y 0) * middle Y j

/-- One null exceptional set is chosen even before all thirteen deck
labels in the countable subgroup, not just before the guest and clocks. -/
theorem all_deck_labels_measured_clock (Γ : Subgroup PGL(2, ℝ)) [Countable Γ]
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    ∃ N : Set (Coord 4), MeasurableSet N ∧ μ N = 0 ∧
      ∀ (k : Fin 13 → Γ) (v : Coord 8) (y : Fin 13 → ℝ) (τ : ℝ),
        let g := fun j => (k j).val
        let X := fun j => nativeDist (g j)
        host v ∈ nativeDomain g → host v ∉ N → 0 ≤ v 7 → (∀ j, 0 ≤ y j) →
        (∀ j, rhs X j v = y j + v 7*(y j)^2) → 0 < Real.cosh (y 2)-Real.cosh (y 1) →
        (∀ j, outer (Real.cosh ∘ y) j=τ*middle (Real.cosh ∘ y) j) → sameFit X v y := by
  classical
  let G (k : Fin 13 → Γ) := fun j => (k j).val
  have H (k : Fin 13 → Γ) := measured_quadratic_clock_common_host_sections (native_domain_open (G
    k))
    (fun j => nativeDist (G k j)) (fun j w hw => native_dist_analytic (G k j) hw.1 (hw.2 j)) μ
  choose N hm h0 hs using H
  refine ⟨⋃ k, N k, MeasurableSet.iUnion hm, measure_iUnion_null h0,?_⟩
  intro k v y τ
  dsimp only
  intro hp hn
  exact hs k v y τ hp fun hk => hn (mem_iUnion.mpr ⟨k,hk⟩)

end C179Analytic.NativeUpperHalfClock
