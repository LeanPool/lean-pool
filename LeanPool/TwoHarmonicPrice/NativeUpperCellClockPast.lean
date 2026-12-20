/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUpperCellRecoveredDrivers

/-! # The actual cell clock and complete midpoint past in the original stopped past -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix BoundedContinuousFunction unitInterval

namespace C201.AppendixB.Path

theorem native_adaptedContinuous_stopped_measurable {Ω G : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (F : Filtration ℝ≥0 mΩ) (g : ℝ≥0 → Ω → G) (hg : ∀ r, @Measurable Ω G (F r) _ (g r))
    (hc : ∀ ω, Continuous (fun r => g r ω)) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) :
    @Measurable Ω G hT.measurableSpace _ (fun ω => g (T ω) ω) := by
  have hga : StronglyAdapted F g := fun r => (hg r).stronglyMeasurable
  have h := measurable_stoppedValue (hga.isStronglyProgressive_of_continuous hc) hT
  have heq : stoppedValue g (fun ω => (T ω : WithTop ℝ≥0)) = (fun ω => g (T ω) ω) := by
    funext ω
    rfl
  rw [heq] at h
  exact h

end C201.AppendixB.Path

namespace C201.AppendixB

attribute [local instance] upperCellTrajectoryMeasurable

theorem upperCellLift_eval_reconstruction (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (r : ℝ≥0) (p : UpperCellTrajectory L) :
    p.2.1 r = fun i =>
      b * (r : ℝ) +
        Real.sqrt 2 *
          ((upperCellFactor mprime eps).mulVec
              ![upperCellRecoveredDriver L b mprime eps 0 r p,
                upperCellRecoveredDriver L b mprime eps 1 r p])
            i := by
  have h :=
    congrArg (fun g : HalfLinePath CellVector => g.1 r)
      (upperCellDriftedPath_recovered b hm he p.2)
  exact h.symm

theorem measurable_upperCellLift_past (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (r : ℝ≥0) :
    @Measurable (UpperCellTrajectory L) CellVector
      (upperCellRecoveredFiltration L b mprime eps r) _ (fun p => p.2.1 r) := by
  let Y := fun p : UpperCellTrajectory L => p.1
  let W := upperCellRecoveredDriver L b mprime eps
  have hW (i : Fin 2) :
    @Measurable (UpperCellTrajectory L) ℝ (upperCellRecoveredFiltration L b mprime eps r) _
      (W i r) :=
    Path.native_driver_past_eval_measurable Y W i le_rfl
  have hv :
    @Measurable (UpperCellTrajectory L) CellVector
      (upperCellRecoveredFiltration L b mprime eps r) _ (fun p => ![W 0 r p, W 1 r p]) := by
    let : MeasurableSpace (UpperCellTrajectory L) :=
      upperCellRecoveredFiltration L b mprime eps r
    apply Measurable.of_eval
    intro i
    fin_cases i <;> exact hW _
  let f (v : CellVector) (i : Fin 2) :=
    b * (r : ℝ) + Real.sqrt 2 * ((upperCellFactor mprime eps).mulVec v) i
  have hf : Measurable f := by fun_prop
  have h := hf.comp hv
  have heq :
    (fun p : UpperCellTrajectory L => p.2.1 r) = f ∘ (fun p => ![W 0 r p, W 1 r p]) :=
    funext (upperCellLift_eval_reconstruction L b hm he r)
  rw [heq]
  exact h

/-- The actual hidden-coordinate rate is adapted to the original initial
draw plus recovered original Brownian history. -/
theorem measurable_upperCellRate_past (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) (r : ℝ≥0) :
    @Measurable (UpperCellTrajectory L) ℝ (upperCellRecoveredFiltration L b mprime eps r) _
      (fun p => upperCellPathDensity L ρ (upperCellPhysicalFlow L r p)) := by
  have hy :=
    Path.native_driver_past_initial_measurable (fun p : UpperCellTrajectory L => p.1)
      (upperCellRecoveredDriver L b mprime eps) r
  have hg := measurable_upperCellLift_past L b hm he r
  have hx :=
    hy.add ((continuous_liftedPathTorusQuotient (upperCellPeriod L)).measurable.comp hg)
  exact (upperCellInitialDensity L ρ).continuous.measurable.comp hx

/-- The actual upper-cell inverse is a bounded stopping time in that same
original enlarged Brownian filtration. -/
theorem upperCellInverseTime_stopping (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (t : ℝ≥0) :
    IsStoppingTime (upperCellRecoveredFiltration L b mprime eps)
      (fun p => (upperCellInverseTime L ρ hc hρ t p : WithTop ℝ≥0)) :=
  SpeedChange.OneSided.oneSided_inverseTime_isStoppingTime (upperCellPhysicalFlow L)
    (upperCellPathDensity L ρ) (upperCellRecoveredFiltration L b mprime eps)
    (measurable_upperCellRate_past L b hm he ρ) hc (fun p => hρ (upperCellHiddenStart L p)) t

theorem upperCellInverseTime_bounded_nnreal (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ}
    (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (t : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellInverseTime L ρ hc hρ t p ≤ t / c.toNNReal :=
  SpeedChange.OneSided.oneSided_inverseTime_bounded (upperCellPhysicalFlow L)
    (upperCellPathDensity L ρ) hc (fun p => hρ (upperCellHiddenStart L p)) t p

theorem upperCellInverseTime_monotone (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (p : UpperCellTrajectory L) :
    Monotone (fun t => upperCellInverseTime L ρ hc hρ t p) := by
  intro s t hst
  apply (upperCellInverseTime_le_iff L ρ hc hρ s _ p).2
  rw [upperCellInverseTime_clock]
  exact_mod_cast hst

theorem measurable_upperCellStoppedLift (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (t : ℝ≥0) :
    @Measurable (UpperCellTrajectory L) CellVector
      (upperCellInverseTime_stopping L b hm he ρ hc hρ t).measurableSpace _
      (fun p => p.2.1 (upperCellInverseTime L ρ hc hρ t p)) :=
  Path.native_adaptedContinuous_stopped_measurable
    (upperCellRecoveredFiltration L b mprime eps) (fun r p => p.2.1 r)
    (measurable_upperCellLift_past L b hm he) (fun p => p.2.1.continuous)
    (upperCellInverseTime L ρ hc hρ t) (upperCellInverseTime_stopping L b hm he ρ hc hρ t)

/-- Extracts the physical interval [0, 2h] from the time-changed trajectory. -/
def upperCellMidpointWindow (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) :
    TorusLiftedPath (upperCellPeriod L) :=
  torusTrajectoryWindow (upperCellPeriod L) 0 (2 * h)
    (upperCellTimeChangedTrajectory L ρ hc hρ p)

theorem upperCellMidpointWindow_center (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) :
    torusPathCenter (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p) =
      p.1 +
        liftedPathTorusQuotient (upperCellPeriod L)
          (p.2.1 (upperCellInverseTime L ρ hc hρ h p)) := by
  have h' :=
    congrArg Prod.fst
      (torusTrajectoryWindow_future (upperCellPeriod L) h
        (upperCellTimeChangedTrajectory L ρ hc hρ p))
  exact h'

theorem upperCellMidpointWindow_past_eval (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) (p : UpperCellTrajectory L) (r : I) :
    (torusPathPast (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p)).1 r =
      p.2.1
          (upperCellInverseTime L ρ hc hρ (h * unitInterval.toNNReal (unitInterval.symm r))
            p) -
        p.2.1 (upperCellInverseTime L ρ hc hρ h p) := by
  have hmid : (2 * h) * unitInterval.toNNReal midpointTime = h := by
    apply NNReal.eq
    change (2 * (h : ℝ)) * (1 / 2) = (h : ℝ)
    ring
  have hpast :
    (2 * h) * unitInterval.toNNReal (midpointPastTime r) =
      h * unitInterval.toNNReal (unitInterval.symm r) := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    change (2 * (h : ℝ)) * ((1 - (r : ℝ)) / 2) = (h : ℝ) * (1 - (r : ℝ))
    ring
  change ((midpointPast (upperCellMidpointWindow L ρ hc hρ h p).2).1 r) = _
  rw [midpointPast_apply]
  change
    (p.2.1
            (upperCellInverseTime L ρ hc hρ
              (0 + (2 * h) * unitInterval.toNNReal (midpointPastTime r)) p) -
          p.2.1 (upperCellInverseTime L ρ hc hρ 0 p)) -
        (p.2.1
            (upperCellInverseTime L ρ hc hρ (0 + (2 * h) * unitInterval.toNNReal midpointTime)
              p) -
          p.2.1 (upperCellInverseTime L ρ hc hρ 0 p)) =
      _
  rw [zero_add, zero_add, hmid, hpast, upperCellInverseTime_zero, p.2.2, sub_zero, sub_zero]

theorem measurable_upperCellMidpoint_center_past (L b : ℝ) {mprime eps : ℝ} (hm : 0 < mprime)
    (he : 0 < eps) (ρ : AddCircle L →ᵇ ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y, c ≤ ρ y) (h : ℝ≥0) :
    @Measurable (UpperCellTrajectory L) (UpperCellTorus L × BasedRealPath CellVector)
      (upperCellInverseTime_stopping L b hm he ρ hc hρ h).measurableSpace _
      (fun p =>
        (torusPathCenter (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p),
          torusPathPast (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p))) := by
  let hs := upperCellInverseTime_stopping L b hm he ρ hc hρ
  have hg := measurable_upperCellStoppedLift L b hm he ρ hc hρ
  have hy :
    @Measurable (UpperCellTrajectory L) (UpperCellTorus L) (hs h).measurableSpace _
      (fun p => p.1) :=
    (Path.native_driver_past_initial_measurable (fun p : UpperCellTrajectory L => p.1)
          (upperCellRecoveredDriver L b mprime eps) 0).mono
      ((hs h).le_measurableSpace_of_const_le (fun _ => bot_le)) le_rfl
  apply Measurable.prodMk
  · have hx :=
      hy.add ((continuous_liftedPathTorusQuotient (upperCellPeriod L)).measurable.comp (hg h))
    have heq := funext (upperCellMidpointWindow_center L ρ hc hρ h)
    rw [heq]
    exact hx
  · let : MeasurableSpace (UpperCellTrajectory L) := (hs h).measurableSpace
    have hclosed : IsClosed {g : C(I, CellVector) | g 0 = 0} :=
      isClosed_eq (continuous_eval_const 0) continuous_const
    have hemb :
      MeasurableEmbedding (Subtype.val : BasedRealPath CellVector → C(I, CellVector)) :=
      (Topology.IsClosedEmbedding.subtypeVal hclosed).measurableEmbedding
    apply hemb.measurable_comp_iff.mp
    apply ContinuousMap.measurable_iff_eval.2
    intro r
    let u := h * unitInterval.toNNReal (unitInterval.symm r)
    have hu : u ≤ h := by
      exact
        mul_le_of_le_one_right (show 0 ≤ h from bot_le)
          (by exact_mod_cast (unitInterval.symm r).2.2)
    have hτ :
      (fun p => (upperCellInverseTime L ρ hc hρ u p : WithTop ℝ≥0)) ≤
        (fun p => (upperCellInverseTime L ρ hc hρ h p : WithTop ℝ≥0)) := by
      intro p
      exact WithTop.coe_le_coe.mpr (upperCellInverseTime_monotone L ρ hc hρ p hu)
    have hgu := (hg u).mono ((hs u).measurableSpace_mono (hs h) hτ) le_rfl
    have heq := funext (fun p => upperCellMidpointWindow_past_eval L ρ hc hρ h p r)
    change
      Measurable
        (fun p =>
          (torusPathPast (upperCellPeriod L) (upperCellMidpointWindow L ρ hc hρ h p)).1 r)
    rw [heq]
    exact hgu.sub (hg h)

end C201.AppendixB
