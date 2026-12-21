/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryTimeChangedUpperCell
public import LeanPool.TwoHarmonicPrice.NativeOriginalBrownianStoppedPath
public import LeanPool.TwoHarmonicPrice.NativeOneSidedInverseClockStopping
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Recovering the original Brownian drivers from the actual positive-noise lift

For mprime>0 and eps>0 this is an exact inverse on every based continuous
lift, not only an almost-sure inverse on a generated support.  The actual
initial-density tilt factors on the initial torus variable, leaving the
independent whole Brownian paths unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction Matrix

namespace C201.AppendixB

/-- Uses the product measurable structure on the initial point and lifted path. -/
abbrev upperCellTrajectoryMeasurable (L : ℝ) : MeasurableSpace (UpperCellTrajectory L) :=
  Prod.instMeasurableSpace

attribute [local instance] upperCellTrajectoryMeasurable

/-- The recovered transverse Brownian path, using the literal drifted lift. -/
def upperCellRecoveredHidden (b mprime : ℝ) (g : HalfLinePath CellVector) :
    ScalarBrownianPath :=
  ⟨⟨fun t => (g.1 t 1 - b * (t : ℝ)) / Real.sqrt (2 * mprime),
      (((continuous_apply 1).comp g.1.continuous).sub
            (continuous_const.mul NNReal.continuous_coe)).div_const
        _⟩,
    by simp [g.2]⟩

/-- The independent visible-noise coordinate is the difference of the two
lifted components; the shared drift and transverse driver cancel. -/
def upperCellRecoveredVisible (eps : ℝ) (g : HalfLinePath CellVector) : ScalarBrownianPath :=
  ⟨⟨fun t => (g.1 t 0 - g.1 t 1) / Real.sqrt (2 * eps),
      (((continuous_apply 0).comp g.1.continuous).sub
            ((continuous_apply 1).comp g.1.continuous)).div_const
        _⟩,
    by simp [g.2]⟩

/-- Recovers the relative visible and shared transverse drivers from the lift. -/
def upperCellRecoveredPair (b mprime eps : ℝ) (g : HalfLinePath CellVector) :
    ScalarBrownianPath × ScalarBrownianPath :=
  (upperCellRecoveredVisible eps g, upperCellRecoveredHidden b mprime g)

@[simp]
theorem upperCellRecoveredVisible_eval (eps : ℝ) (g : HalfLinePath CellVector) (t : ℝ≥0) :
    (upperCellRecoveredVisible eps g).1 t = (g.1 t 0 - g.1 t 1) / Real.sqrt (2 * eps) :=
  rfl

@[simp]
theorem upperCellRecoveredHidden_eval (b mprime : ℝ) (g : HalfLinePath CellVector) (t : ℝ≥0) :
    (upperCellRecoveredHidden b mprime g).1 t =
      (g.1 t 1 - b * (t : ℝ)) / Real.sqrt (2 * mprime) :=
  rfl

theorem continuous_upperCellRecoveredPair (b mprime eps : ℝ) :
    Continuous (upperCellRecoveredPair b mprime eps) := by
  have heval : Continuous (fun p : HalfLinePath CellVector × ℝ≥0 => p.1.1 p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact
      (((continuous_apply 0).comp heval).sub ((continuous_apply 1).comp heval)).div_const _
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact
      (((continuous_apply 1).comp heval).sub
            (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd))).div_const
        _

theorem measurable_upperCellRecoveredPair (b mprime eps : ℝ) :
    Measurable (upperCellRecoveredPair b mprime eps) :=
  (continuous_upperCellRecoveredPair b mprime eps).measurable

theorem upperCellRecoveredPair_drifted (b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (w : ScalarBrownianPath × ScalarBrownianPath) :
    upperCellRecoveredPair b mprime eps (upperCellDriftedPath b mprime eps w) = w := by
  have hm' : Real.sqrt (2 * mprime) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hm)).ne'
  have he' : Real.sqrt (2 * eps) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) he)).ne'
  have hsm : Real.sqrt (2 * mprime) = Real.sqrt 2 * Real.sqrt mprime :=
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) mprime
  have hse : Real.sqrt (2 * eps) = Real.sqrt 2 * Real.sqrt eps :=
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) eps
  apply Prod.ext
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change
      ((upperCellDriftedPath b mprime eps w).1 t 0 -
            (upperCellDriftedPath b mprime eps w).1 t 1) /
          Real.sqrt (2 * eps) =
        w.1.1 t
    apply (div_eq_iff he').2
    simp [upperCellDriftedPath_eval, upperCellFactor, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hse];
    ring
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change
      ((upperCellDriftedPath b mprime eps w).1 t 1 - b * (t : ℝ)) / Real.sqrt (2 * mprime) =
        w.2.1 t
    apply (div_eq_iff hm').2
    simp [upperCellDriftedPath_eval, upperCellFactor, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hsm];
    ring

theorem upperCellDriftedPath_recovered (b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (g : HalfLinePath CellVector) :
    upperCellDriftedPath b mprime eps (upperCellRecoveredPair b mprime eps g) = g := by
  have hsm : Real.sqrt (2 * mprime) = Real.sqrt 2 * Real.sqrt mprime :=
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) mprime
  have hse : Real.sqrt (2 * eps) = Real.sqrt 2 * Real.sqrt eps :=
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) eps
  have htwo : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmroot : Real.sqrt mprime ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have heroot : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  funext i
  fin_cases i <;>
        simp [upperCellDriftedPath_eval, upperCellFactor, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, upperCellRecoveredPair, hsm, hse] <;>
      field_simp [htwo, hmroot, heroot] <;>
    ring

/-- Identifies the pair of noise paths with the drifted lift by a measurable equivalence. -/
def upperCellBrownianPathEquiv (b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime) (he : 0 < eps) :
    (ScalarBrownianPath × ScalarBrownianPath) ≃ᵐ HalfLinePath CellVector
    where
  toFun := upperCellDriftedPath b mprime eps
  invFun := upperCellRecoveredPair b mprime eps
  left_inv := upperCellRecoveredPair_drifted b hm he
  right_inv := upperCellDriftedPath_recovered b hm he
  measurable_toFun := measurable_upperCellDriftedPath b mprime eps
  measurable_invFun := measurable_upperCellRecoveredPair b mprime eps

theorem upperCellRecoveredPair_hasLaw (b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) :
    HasLaw (upperCellRecoveredPair b mprime eps)
      (nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw)
      ((nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw).map
        (upperCellDriftedPath b mprime eps)) := by
  refine ⟨(measurable_upperCellRecoveredPair b mprime eps).aemeasurable, ?_⟩
  rw [Measure.map_map (measurable_upperCellRecoveredPair b mprime eps)
      (measurable_upperCellDriftedPath b mprime eps)]
  have h : upperCellRecoveredPair b mprime eps ∘ upperCellDriftedPath b mprime eps = id :=
    funext (upperCellRecoveredPair_drifted b hm he)
  rw [h, Measure.map_id]

section ProductTilt

variable {A N : Type*} [TopologicalSpace A] [TopologicalSpace N] [MeasurableSpace A]
  [BorelSpace A] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology A]
  [SecondCountableTopology N]

omit [BorelSpace N] [SecondCountableTopology A] in
/-- An initial-only density tilt changes only the initial factor of the
actual product measure.  Both the density and its normalization are exact. -/
theorem normalizedDensityMeasure_product_fst (η : Measure A)
    (ν : Measure N) [IsProbabilityMeasure ν] (ρ : A →ᵇ ℝ) :
    SpeedChange.normalizedDensityMeasure (ρ.compContinuous ⟨Prod.fst, continuous_fst⟩)
        (η.prod ν) =
      (SpeedChange.normalizedDensityMeasure ρ η).prod ν := by
  let f : A → ℝ≥0∞ := fun a => ENNReal.ofReal (ρ a)
  have hf : Measurable f := ENNReal.continuous_ofReal.measurable.comp ρ.continuous.measurable
  have hmass : ((η.withDensity f).prod ν) univ = (η.withDensity f) univ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
  change
    (((η.prod ν).withDensity (fun p => f p.1)) univ)⁻¹ •
        ((η.prod ν).withDensity (fun p => f p.1)) =
      (((η.withDensity f) univ)⁻¹ • η.withDensity f).prod ν
  rw [← prod_withDensity_left hf, hmass, Measure.prod_smul_left]

end ProductTilt

/-- Pulls the transverse density back along the second torus coordinate. -/
def upperCellInitialDensity (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) : UpperCellTorus L →ᵇ ℝ :=
  ρ.compContinuous ⟨fun x => x (1 : Fin 2), continuous_apply 1⟩

/-- Weights torus Haar measure by the transverse density and normalizes it. -/
def upperCellTiltedInitialLaw (L : ℝ) [Fact (0 < L)] (ρ : AddCircle L →ᵇ ℝ) :
    Measure (UpperCellTorus L) :=
  SpeedChange.normalizedDensityMeasure (upperCellInitialDensity L ρ) (upperCellHaar L)

theorem upperCellClockSourceLaw_product (L : ℝ) [Fact (0 < L)] (ρ : AddCircle L →ᵇ ℝ)
    (b mprime eps : ℝ) :
    upperCellClockSourceLaw L ρ b mprime eps =
      (upperCellTiltedInitialLaw L ρ).prod
        ((nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw).map
          (upperCellDriftedPath b mprime eps)) := by
  exact
    normalizedDensityMeasure_product_fst (upperCellHaar L)
      ((nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw).map
        (upperCellDriftedPath b mprime eps))
      (upperCellInitialDensity L ρ)

/-- The exact recovered start/noise product law under the actual tilted
clock-source measure. -/
theorem upperCellClockSourceLaw_recovery (L : ℝ) [Fact (0 < L)] (ρ : AddCircle L →ᵇ ℝ) (b : ℝ)
    {mprime eps : ℝ} (hm : 0 < mprime) (he : 0 < eps) :
    HasLaw (fun p : UpperCellTrajectory L => (p.1, upperCellRecoveredPair b mprime eps p.2))
      ((upperCellTiltedInitialLaw L ρ).prod
        (nativeScalarBrownianPathLaw.prod nativeScalarBrownianPathLaw))
      (upperCellClockSourceLaw L ρ b mprime eps) := by
  refine
    ⟨(measurable_fst.prodMk
          ((measurable_upperCellRecoveredPair b mprime eps).comp
            measurable_snd)).aemeasurable,
      ?_⟩
  rw [upperCellClockSourceLaw_product]
  change
    ((upperCellTiltedInitialLaw L ρ).prod _).map
        (Prod.map id (upperCellRecoveredPair b mprime eps)) =
      _
  rw [←
    Measure.map_prod_map _ _ measurable_id (measurable_upperCellRecoveredPair b mprime eps),
    Measure.map_id, (upperCellRecoveredPair_hasLaw b hm he).map_eq]

end C201.AppendixB
