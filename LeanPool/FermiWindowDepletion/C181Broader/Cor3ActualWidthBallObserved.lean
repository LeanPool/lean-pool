/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualWidthBall
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualCountReadback
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Width-ball comparison for the two genuinely observed count laws -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology
namespace C181Broader

/-- A momentum translation changes neither the genuine canonical
depletion rate nor its admissible field set. -/
theorem cor3_actual_depletion_center_momentum {d : ℕ}
    (A F : Set (PhysicalSpace d)) (b : PhysicalSpace d) (x : ℝ) :
    cor3ActualDepletionRate A (physicalTranslate b F) x = cor3ActualDepletionRate A F x := by
  unfold cor3ActualDepletionRate
  simp_rw [cor3_actual_pressure_center_momentum]

/-- The phase-volume factor of an original momentum body is unchanged
by translation in the same physical Euclidean Haar measure. -/
theorem cor3_actual_momentum_volume_translate {d : ℕ}
    (F : Set (PhysicalSpace d)) (b : PhysicalSpace d) :
    volume.real (physicalTranslate b F) = volume.real F := by
  let e := Homeomorph.addLeft b
  have mp : MeasurePreserving e (volume : Measure (PhysicalSpace d)) volume :=
    measurePreserving_add_left volume b
  have h := mp.measure_preimage_emb e.measurableEmbedding (e '' F)
  rw [preimage_image_eq _ e.injective] at h
  exact congrArg ENNReal.toReal h.symm

/-- Translating the spherical sea means translating the physical ball,
not applying a new frequency normalization. -/
theorem cor3_actual_translate_spherical_sea {d : ℕ} (b : PhysicalSpace d) (r : ℝ) :
    physicalTranslate b (Metric.closedBall 0 r) = Metric.closedBall b r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change dist (b + z) b ≤ r
    calc
      _ = dist (b + z) (b + 0) := by rw [add_zero]
      _ = dist z 0 := dist_add_left _ _ _
      _ ≤ r := hz
  · intro hy
    refine ⟨-b + y, ?_, add_neg_cancel_left b y⟩
    change dist (-b + y) 0 ≤ r
    have he : (0 : PhysicalSpace d) = -b + b := (neg_add_cancel b).symm
    rw [he, dist_add_left]
    exact hy

/-- Spherical-sea Corollary 3 for an arbitrary momentum center. The
weak and strict conclusions refer to original absolute quota x, and
the comparison quota is below the actual mean of the width ball. -/
theorem cor3_actual_spherical_sea_width_ball_depletion_any_center {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (b : PhysicalSpace d) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real (Metric.closedBall b r) / (2 * Real.pi) ^ d) :
    let F := Metric.closedBall b r
    let B := cor3NativeWidthBall A
    x < volume.real B * volume.real F / (2 * Real.pi)^d ∧
    cor3ActualDepletionRate A F x ≤ cor3ActualDepletionRate B F x ∧
      ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) →
        cor3ActualDepletionRate A F x < cor3ActualDepletionRate B F x) := by
  dsimp only
  rw [← cor3_actual_translate_spherical_sea b r, cor3_actual_momentum_volume_translate] at hxν
  rw [← cor3_actual_translate_spherical_sea b r, cor3_actual_momentum_volume_translate,
    cor3_actual_depletion_center_momentum, cor3_actual_depletion_center_momentum]
  exact cor3_actual_spherical_sea_width_ball_depletion hd A hA cA iA hr hx hxν

/-- Exact original observed counts and lower tails on both apertures,
at the same absolute quota and all real radii. The two supplied laws
are ordered-determinantal realizations of the original spherical sea,
not couplings, replacement spectra or synthetic lower bounds. -/
theorem cor3_actual_spherical_sea_width_ball_observed {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (b : PhysicalSpace d) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real (Metric.closedBall b r) / (2 * Real.pi) ^ d)
    (Ω Ξ : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)] [∀ R, MeasurableSpace (Ξ R)]
    (P : ∀ R, Measure (Ω R)) (Q : ∀ R, Measure (Ξ R))
    (S : ∀ R, Ω R → Finset (PhysicalSpace d)) (T : ∀ R, Ξ R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (S R ω).card) (P R))
    (hT : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (T R ω).card) (Q R))
    (lawS : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (Metric.closedBall b r)))
    (lawT : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (Q R) (T R)
      (volume.restrict (R • cor3NativeWidthBall A)) (eq10AngularCountKernel (Metric.closedBall b
        r)))
    (k : ℝ → ℕ) (hk : Tendsto (fun R : ℝ ↦ (k R : ℝ) / R^d) atTop (𝓝 x)) :
    let F := Metric.closedBall b r
    let B := cor3NativeWidthBall A
    let IA := cor3ActualDepletionRate A F x
    let IB := cor3ActualDepletionRate B F x
    let ρA (R : ℝ) := Measure.map (fun ω ↦ (S R ω).card) (P R)
    let ρB (R : ℝ) := Measure.map (fun ω ↦ (T R ω).card) (Q R)
    x < volume.real B * volume.real F / (2 * Real.pi)^d ∧ IA ≤ IB ∧
    ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) → IA < IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real {k R}) / R^(d + 1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real (Iic (k R))) / R^(d + 1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real {k R}) / R^(d + 1)) atTop (𝓝 IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real (Iic (k R))) / R^(d + 1)) atTop (𝓝 IB) := by
  intro F B IA IB ρA ρB
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨b, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      hr)⟩
  obtain ⟨Bc, Bv, Bi⟩ := cor3_actual_width_ball_geometry hd A hA iA
  obtain ⟨dom, le, lt⟩ := cor3_actual_spherical_sea_width_ball_depletion_any_center hd A hA cA iA b
    hr hx hxν
  obtain ⟨mA, tA⟩ := cor3_actual_depletion_rate_observed hd A F hA cA iA Fc Fv Fi
    Ω P S hS lawS k hx hxν hk
  obtain ⟨mB, tB⟩ := cor3_actual_depletion_rate_observed hd B F Bc Bv Bi Fc Fv Fi
    Ξ Q T hT lawT k hx dom hk
  exact ⟨dom, le, lt, mA, tA, mB, tB⟩

end C181Broader
