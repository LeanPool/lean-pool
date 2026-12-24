/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellExpCoupling

/-! # Exact stationary Exp(1) statistic and its native twisted-cell readback -/
@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal BoundedContinuousFunction MeasureTheory

namespace C201.AppendixB.StationaryExp

/-- Read the nth cosine of the original unwrapped visible displacement. -/
def trajectoryCos (L : ℝ) (n : ℤ) (z : TorusLiftedTrajectory (upperCellPeriod L) × ℝ) : ℝ :=
  Real.cos ((n : ℝ) * z.1.2.1 z.2.toNNReal (0 : Fin 2))

theorem measurable_trajectoryCos (L : ℝ) (n : ℤ) : Measurable (trajectoryCos L n) := by
  have h :
    Continuous
      (fun z : TorusLiftedTrajectory (upperCellPeriod L) × ℝ => z.1.2.1 z.2.toNNReal) :=
    continuous_trajectoryIncrementEval (upperCellPeriod L) continuous_fst
      (continuous_real_toNNReal.comp continuous_snd)
  exact
    Real.continuous_cos.measurable.comp
      (measurable_const.mul (((continuous_apply (0 : Fin 2)).comp h).measurable))

/-- The literal C_n of the existing native stationary changed trajectory law. -/
def nativeStationaryCorrelation (L : ℝ) [Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {lo : ℝ}
    (lo_pos : 0 < lo) (dlo : ∀ x, lo ≤ d x) (b m eps : ℝ) (n : ℤ) : ℝ :=
  ∫ z,
    trajectoryCos L n
      z ∂(nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps).prod (expMeasure 1)

private theorem bindLag {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] {μ : Measure A} {ν : Measure B} {η : Measure D}
    [IsProbabilityMeasure μ] {E : Measure ℝ} [IsProbabilityMeasure E]
    {f : A → B} {g : D → A × ℝ} (hf : MeasurePreserving f μ ν)
    (hg : MeasurePreserving g η (μ.prod E)) :
    MeasurePreserving ((Prod.map f id) ∘ g) η (ν.prod E) :=
  (hf.prod (MeasurePreserving.id E)).comp hg

section

variable (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {lo : ℝ} (lo_pos : 0 < lo)
  (dlo : ∀ x, lo ≤ d x)

/-- Applies the cell time change and carries through the original sampled lag. -/
def originalLagMap (b m eps : ℝ) (z : Draw) : TorusLiftedTrajectory (upperCellPeriod L) × ℝ :=
  (upperCellTimeChangedTrajectory L d lo_pos dlo (packLaggedBase L b m eps z).1, z.2.2.2.1)

variable (hd : (∫ y in 0..L, d (y : AddCircle L)) = L)
include hd in
theorem originalLagMap_preserves (b m eps : ℝ) :
    MeasurePreserving (originalLagMap L d lo_pos dlo b m eps) (originalDraw L d)
      ((nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps).prod
        (expMeasure 1)) := by
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
  let I := PhysicalExp.initialLaw L ρ
  let E := expMeasure 1
  let ν := nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps
  let ξ := upperCellTimeChangedTrajectory L d lo_pos dlo
  have d0 (x : AddCircle L) : 0 ≤ d x := lo_pos.le.trans (dlo x)
  let : IsProbabilityMeasure I :=
    PhysicalExp.initialLaw_probability hL.out ρc (fun y => d0 (y : AddCircle L)) hd
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
  have xi :
    @MeasurePreserving (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L))
      Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) ξ
      (upperCellClockSourceLaw L d b m eps) ν :=
    @MeasurePreserving.mk _ _ Prod.instMeasurableSpace
      (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _ _ _
      (measurable_upperCellTimeChangedTrajectory L d lo_pos dlo) rfl
  let :
    @IsProbabilityMeasure (UpperCellTrajectory L) Prod.instMeasurableSpace
      (upperCellClockSourceLaw L d b m eps) :=
    upperCellClockSourceLaw_probability L d lo_pos dlo b m eps
  have all :=
    @bindLag (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L)) Draw
      Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _
      (upperCellClockSourceLaw L d b m eps) ν (originalDraw L d)
      (upperCellClockSourceLaw_probability L d lo_pos dlo b m eps)
      E _ ξ
      (packLaggedBase L b m eps) xi (packLaggedBase_preserves L b m eps d d0 hd)
  exact all

end

/-- State pushforward and pathwise evaluation identify the four-factor
experiment with the existing native stationary-law Exp(1) cosine. -/
theorem stationaryCorrelation_eq_four_factor (L b m eps : ℝ) [hL : Fact (0 < L)] (hm : 0 ≤ m)
    (he : 0 ≤ eps) (d : AddCircle L →ᵇ ℝ) {lo hi : ℝ} (lo_pos : 0 < lo) (dlo : ∀ x, lo ≤ d x)
    (dhi : ∀ x, d x ≤ hi) (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) (n : ℤ) :
    let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
    let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
    nativeStationaryCorrelation L d lo_pos dlo b m eps n =
      PhysicalExp.initialPhysicalCorrelation PhysicalExp.scalarDriver
        PhysicalExp.scalarDriver_continuous PhysicalExp.scalarDriver m b eps ρ ρc lo_pos
        (fun y => dlo (y : AddCircle L)) (fun y => dhi (y : AddCircle L))
        nativeScalarBrownianPathLaw nativeScalarBrownianPathLaw L n := by
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
  let W := nativeScalarBrownianPathLaw
  let I := PhysicalExp.initialLaw L ρ
  let E := expMeasure 1
  let ν := nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps
  let ξ := upperCellTimeChangedTrajectory L d lo_pos dlo
  have d0 (x : AddCircle L) : 0 ≤ d x := lo_pos.le.trans (dlo x)
  let : IsProbabilityMeasure I :=
    PhysicalExp.initialLaw_probability hL.out ρc (fun y => d0 (y : AddCircle L)) hd
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
  let F (z : Draw) := (ξ (packLaggedBase L b m eps z).1, z.2.2.2.1)
  have F_pres : MeasurePreserving F (originalDraw L d) (ν.prod E) :=
    originalLagMap_preserves L d lo_pos dlo hd b m eps
  let C := trajectoryCos L n
  have Cmap : (∫ z, C z ∂ν.prod E) = ∫ z, C (F z) ∂originalDraw L d := by
    rw [← F_pres.map_eq, integral_map F_pres.aemeasurable]
    exact (measurable_trajectoryCos L n).aestronglyMeasurable
  let D : ℝ × Driver × ℝ × Driver → ℝ :=
    PhysicalExp.initialDisplacement PhysicalExp.scalarDriver
      PhysicalExp.scalarDriver_continuous PhysicalExp.scalarDriver m b eps ρ ρc lo_pos
      (fun y => dlo (y : AddCircle L)) (fun y => dhi (y : AddCircle L))
  let read (q : ℝ × Driver × ℝ × Driver) := Real.cos ((n : ℝ) * D q)
  have e : (fun z : Draw => C (F z)) =ᵐ[originalDraw L d] fun z => read z.2 := by
    filter_upwards [originalLag_ae_nonnegative L d d0 hd] with z hz
    have h := coupled_visible_read L b m eps hm he d lo_pos dlo dhi z hz
    change
      Real.cos
          ((n : ℝ) * (ξ (packLaggedBase L b m eps z).1).2.1 z.2.2.2.1.toNNReal (0 : Fin 2)) =
        Real.cos ((n : ℝ) * D z.2)
    rw [h]
  have r_m : Measurable read :=
    Real.continuous_cos.measurable.comp
      (measurable_const.mul
        (PhysicalExp.initialDisplacement_measurable PhysicalExp.scalarDriver
          PhysicalExp.scalarDriver_continuous PhysicalExp.scalarDriver m b eps ρ ρc lo_pos _ _
          PhysicalExp.scalarDriver_measurable PhysicalExp.scalarDriver_measurable
          PhysicalExp.scalarDriver_continuous))
  have drop :
    MeasurePreserving (Prod.snd : Draw → ℝ × Driver × ℝ × Driver) (originalDraw L d)
      (I.prod (W.prod (E.prod W))) :=
    measurePreserving_snd
  change (∫ z, C z ∂ν.prod E) = ∫ q, read q ∂I.prod (W.prod (E.prod W))
  rw [Cmap, integral_congr_ae e, ← drop.map_eq,
    integral_map drop.aemeasurable r_m.aestronglyMeasurable]

/-- Match the stationary-law C_n to the supplied checked closed-cell solution,
using its actual extension with both twisted endpoint equations. -/
theorem stationaryCorrelation_eq_closedCell (L b m eps : ℝ) [hL : Fact (0 < L)] (hm : 0 < m)
    (he : 0 ≤ eps) (d : AddCircle L →ᵇ ℝ) {lo : ℝ} (lo_pos : 0 < lo) (dlo : ∀ x, lo ≤ d x)
    (hd : (∫ y in 0..L, d (y : AddCircle L)) = L) (n : ℤ) {f p : ℝ → ℂ}
    (solves :
      CellEnergy.Solves m b (fun t => d (t : AddCircle L) + eps * (n : ℝ) ^ 2)
        (fun t => d (t : AddCircle L) • CellEnergy.phase n t) L f p)
    (ft : f L = CellEnergy.phase n L * f 0) (pt : p L = CellEnergy.phase n L * p 0) :
    nativeStationaryCorrelation L d lo_pos dlo b m eps n =
      (1 / L) * ∫ y in 0..L, d (y : AddCircle L) * (f y * CellEnergy.phase n (-y)).re := by
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
  have ρper : Periodic ρ L := fun t => by
    change d ((t + L : ℝ) : AddCircle L) = d (t : AddCircle L)
    rw [AddCircle.coe_add_period]
  have dhi (x : AddCircle L) : d x ≤ ‖d‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using d.norm_coe_le_norm x)
  obtain ⟨G, Gf, _⟩ := Quasiperiodic.extend_cell_solution n ρ hL.out ρc ρper solves ft pt
  obtain ⟨F, _, C, F0, _, C0, fb, _, f₂b⟩ := G.bounds
  have fixed (y : ℝ) :
    PhysicalExp.physicalCorrelation (CellKilling.position PhysicalExp.scalarDriver m b y)
        (CellKilling.continuous_position_sample PhysicalExp.scalarDriver_continuous m b y) ρ
        ρc lo_pos (fun y => dlo (y : AddCircle L)) (fun y => dhi (y : AddCircle L))
        PhysicalExp.scalarDriver eps y nativeScalarBrownianPathLaw nativeScalarBrownianPathLaw
        n =
      (G.f y * CellEnergy.phase n (-y)).re :=
    PhysicalExp.nativePhysicalExpCorrelation nativeScalarBrownianPathLaw_isPreBrownian
      PhysicalExp.scalarDriver_measurable PhysicalExp.scalarDriver_continuous
      nativeScalarBrownianPathLaw_isPreBrownian PhysicalExp.scalarDriver_measurable
      PhysicalExp.scalarDriver_continuous hm he n ρ ρc lo_pos (fun y => dlo (y : AddCircle L))
      (fun y => dhi (y : AddCircle L)) G.f_deriv G.p_deriv F0 fb C0 f₂b
  rw [stationaryCorrelation_eq_four_factor L b m eps hm.le he d lo_pos dlo dhi hd n,
    PhysicalExp.initialPhysicalCorrelation_readback _ _ _ _ _ _ _ _ _ _ _ _ _
      PhysicalExp.scalarDriver_measurable PhysicalExp.scalarDriver_measurable
      PhysicalExp.scalarDriver_continuous hL.out hd n G.f fixed]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' : y ∈ Icc 0 L := by simpa only [uIcc_of_le hL.out.le] using hy
  change ρ y * (G.f y * CellEnergy.phase n (-y)).re = ρ y * (f y * CellEnergy.phase n (-y)).re
  rw [Gf hy']

end C201.AppendixB.StationaryExp
