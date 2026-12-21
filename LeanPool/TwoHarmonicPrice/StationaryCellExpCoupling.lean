/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellHaarReadback

/-! # The original stationary path and independent physical lag on one product law -/
@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal BoundedContinuousFunction MeasureTheory Matrix

namespace C201.AppendixB.StationaryExp

/-- Gives the based scalar continuous path used for a Brownian driver. -/
abbrev Driver :=
  ScalarBrownianPath
/-- Bundles visible and transverse starts, shared noise, lag and relative noise. -/
abbrev Draw :=
  VisibleCircle × ℝ × Driver × ℝ × Driver

/-- Draw visible Haar, real hidden start, common path, independent Exp(1),
and independent relative path in this order. -/
def originalDraw (L : ℝ) (d : AddCircle L →ᵇ ℝ) : Measure Draw :=
  let W := nativeScalarBrownianPathLaw
  (circleHaar (2 * Real.pi)).prod
    ((PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))).prod
      (W.prod ((expMeasure 1).prod W)))

/-- Builds the unclocked lifted trajectory and carries through the sampled lag. -/
def packLaggedBase (L b m eps : ℝ) (z : Draw) : UpperCellTrajectory L × ℝ :=
  (packBase L b m eps ((z.1, z.2.1), z.2.2.2.2, z.2.2.1), z.2.2.2.1)

attribute [-instance] torusLiftedTrajectoryMeasurableSpace in
/-- Exact pushforward to the normalized native density-tilted old-time law,
with the original independent physical lag carried through. -/
theorem packLaggedBase_preserves (L b m eps : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ)
    (d0 : ∀ x, 0 ≤ d x) (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) :
    MeasurePreserving (packLaggedBase L b m eps) (originalDraw L d)
      ((upperCellClockSourceLaw L d b m eps).prod (expMeasure 1)) := by
  let V := circleHaar (2 * Real.pi)
  let I := PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))
  let W := nativeScalarBrownianPathLaw
  let E := expMeasure 1
  let : IsProbabilityMeasure I :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => d0 (y : AddCircle L)) hd
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
  have h1 := (MeasurePreserving.id W).prod (Measure.measurePreserving_swap (μ := E) (ν := W))
  have h2 :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc W W E)
  have h3 := (Measure.measurePreserving_swap (μ := W) (ν := W)).prod (MeasurePreserving.id E)
  have hinner := h3.comp (h2.comp h1)
  have hout := (MeasurePreserving.id V).prod ((MeasurePreserving.id I).prod hinner)
  have align₁ :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc V I ((W.prod W).prod E))
  have align₂ :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc (V.prod I) (W.prod W) E)
  have pack :
    MeasurePreserving (packBase L b m eps) ((V.prod I).prod (W.prod W))
      (upperCellClockSourceLaw L d b m eps) :=
    ⟨(measurable_packStart L).prodMap (measurable_upperCellDriftedPath b m eps),
      clockSource_push_exact L b m eps d d0 hd⟩
  have h := (pack.prod (MeasurePreserving.id E)).comp (align₂.comp (align₁.comp hout))
  exact h

/-- The actual independent Exp(1) lag is nonnegative almost surely. -/
theorem expOne_ae_nonnegative : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure 1 (Iio 0) = 0
  change (volume.withDensity (exponentialPDF 1)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

theorem originalLag_ae_nonnegative (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ)
    (d0 : ∀ x, 0 ≤ d x) (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) :
    ∀ᵐ z ∂originalDraw L d, 0 ≤ z.2.2.2.1 := by
  let : IsProbabilityMeasure (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))) :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => d0 (y : AddCircle L)) hd
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have lagmap :
    MeasurePreserving (fun z : Draw => z.2.2.2.1) (originalDraw L d) (expMeasure 1) :=
    measurePreserving_fst.comp
      (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))
  exact ae_of_ae_map lagmap.aemeasurable (lagmap.map_eq.symm ▸ expOne_ae_nonnegative)

theorem drifted_hidden (b m eps : ℝ) (_hm : 0 ≤ m) (a c : Driver) (t : ℝ≥0) :
    (upperCellDriftedPath b m eps (a, c)).1 t (1 : Fin 2) =
      b * (t : ℝ) + Real.sqrt (2 * m) * PhysicalExp.scalarDriver t c := by
  rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
  simp [Matrix.mulVec, dotProduct, upperCellFactor, Fin.sum_univ_two,
    PhysicalExp.scalarDriver]
  ring

theorem drifted_visible (b m eps : ℝ) (_hm : 0 ≤ m) (_he : 0 ≤ eps) (a c : Driver) (t : ℝ≥0) :
    (upperCellDriftedPath b m eps (a, c)).1 t (0 : Fin 2) =
      b * (t : ℝ) + Real.sqrt (2 * m) * PhysicalExp.scalarDriver t c +
        Real.sqrt (2 * eps) * PhysicalExp.scalarDriver t a := by
  rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num),
    Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
  simp [Matrix.mulVec, dotProduct, upperCellFactor, Fin.sum_univ_two,
    PhysicalExp.scalarDriver]
  ring

/-- Pathwise readback of the inverse clock and the visible winding on the
very same Brownian pair as the four-factor experiment. -/
theorem coupled_visible_read (L b m eps : ℝ) (hm : 0 ≤ m) (he : 0 ≤ eps)
    (d : AddCircle L →ᵇ ℝ) {lo hi : ℝ} (lo_pos : 0 < lo) (dlo : ∀ x, lo ≤ d x)
    (dhi : ∀ x, d x ≤ hi) (z : Draw) (hz : 0 ≤ z.2.2.2.1) :
    let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
    let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
    (upperCellTimeChangedTrajectory L d lo_pos dlo (packLaggedBase L b m eps z).1).2.1
        z.2.2.2.1.toNNReal (0 : Fin 2) =
      PhysicalExp.initialDisplacement PhysicalExp.scalarDriver
        PhysicalExp.scalarDriver_continuous PhysicalExp.scalarDriver m b eps ρ ρc lo_pos
        (fun y => dlo (y : AddCircle L)) (fun y => dhi (y : AddCircle L)) z.2 := by
  let y := z.2.1
  let a := z.2.2.2.2
  let c := z.2.2.1
  let h := z.2.2.2.1
  let x := packBase L b m eps ((z.1, y), a, c)
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
  let Y := CellKilling.position PhysicalExp.scalarDriver m b y
  let Yc := CellKilling.continuous_position_sample PhysicalExp.scalarDriver_continuous m b y
  have orbit (r : ℝ) (hr : 0 ≤ r) :
    upperCellPathDensity L d (upperCellPhysicalFlow L r.toNNReal x) = ρ (Y r c) := by
    change
      d
          ((show AddCircle L from packStart L (z.1, y) 1) +
            ((upperCellDriftedPath b m eps (a, c)).1 r.toNNReal (1 : Fin 2) : AddCircle L)) =
        d (Y r c : AddCircle L)
    erw [packStart_hidden, ← AddCircle.coe_add, drifted_hidden b m eps hm,
      Real.coe_toNNReal r hr]
    change
      d
          ((y + (b * r + Real.sqrt (2 * m) * PhysicalExp.scalarDriver r.toNNReal c) : ℝ) :
            AddCircle L) =
        d (Y r c : AddCircle L)
    rw [← add_assoc]
    rfl
  have ht :=
    PhysicalExp.inverseDate_eq_oneSided Y Yc ρ ρc lo_pos (fun y => dlo (y : AddCircle L))
      (fun y => dhi (y : AddCircle L)) (upperCellPhysicalFlow L) (upperCellPathDensity L d)
      (fun p => dlo (upperCellHiddenStart L p)) c orbit h.toNNReal
  let s :=
    PhysicalExp.inverseDate Y Yc ρ ρc lo_pos (fun y => dlo (y : AddCircle L))
      (fun y => dhi (y : AddCircle L)) c h
  let t := upperCellInverseTime L d lo_pos dlo h.toNNReal x
  have hs : s = (t : ℝ) := by
    rw [Real.coe_toNNReal h hz] at ht
    exact ht
  change
    (upperCellDriftedPath b m eps (a, c)).1 t 0 =
      Y s c - y + Real.sqrt (2 * eps) * PhysicalExp.scalarDriver s.toNNReal a
  rw [drifted_visible b m eps hm he, hs, Real.toNNReal_coe]
  unfold Y CellKilling.position
  rw [Real.toNNReal_coe]
  ring

end C201.AppendixB.StationaryExp
