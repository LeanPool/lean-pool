/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUpperCellInverseClock
public import LeanPool.TwoHarmonicPrice.StationaryLiftedWindows

/-! # The stationary whole lifted trajectory of the physical cell -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction NNReal

namespace C201.AppendixB

variable (L : ℝ) (ρ : AddCircle L →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ y, m ≤ ρ y)

/-- Keep the actual torus start and read the entire real lift at the positive inverse clock.
-/
def upperCellTimeChangedTrajectory (p : UpperCellTrajectory L) :
    TorusLiftedTrajectory (upperCellPeriod L) := by
  let clock : C(ℝ≥0, ℝ≥0) :=
    ⟨(fun q : ℝ≥0 × UpperCellTrajectory L => upperCellInverseTime L ρ hm hρ q.1 q.2) ∘
        (fun t => (t, p)),
      (continuous_upperCellInverseTime L ρ hm hρ).comp
        (continuous_id.prodMk continuous_const)⟩
  let lift : C(ℝ≥0, CellVector) := p.2.1.comp clock
  have hzero : lift 0 = 0 := by
    change p.2.1 (upperCellInverseTime L ρ hm hρ 0 p) = 0
    rw [upperCellInverseTime_zero, p.2.2]
  exact (p.1, ⟨lift, hzero⟩)

@[simp]
theorem upperCellTimeChangedTrajectory_start (p : UpperCellTrajectory L) :
    (upperCellTimeChangedTrajectory L ρ hm hρ p).1 = p.1 :=
  rfl

@[simp]
theorem upperCellTimeChangedTrajectory_increment (p : UpperCellTrajectory L) (t : ℝ≥0) :
    (upperCellTimeChangedTrajectory L ρ hm hρ p).2.1 t =
      p.2.1 (upperCellInverseTime L ρ hm hρ t p) :=
  rfl

/-- Every old-time lifted increment is retained, including its unwrapped winding. -/
theorem upperCellTimeChangedTrajectory_reads_oldTime (p : UpperCellTrajectory L) (u : ℝ≥0) :
    ∃ t : ℝ≥0,
      upperCellInverseTime L ρ hm hρ t p = u ∧
        (upperCellTimeChangedTrajectory L ρ hm hρ p).2.1 t = p.2.1 u := by
  obtain ⟨t, ht⟩ :=
    SpeedChange.OneSided.inverseTime_surjective (upperCellPhysicalFlow L)
      (upperCellPathDensity L ρ) hm (fun p => hρ (upperCellHiddenStart L p)) p u
  refine ⟨t, ht, ?_⟩
  rw [upperCellTimeChangedTrajectory_increment,
    show upperCellInverseTime L ρ hm hρ t p = u from ht]

/-- Projecting the time-changed lift gives exactly the new physical position. -/
theorem upperCellTimeChangedTrajectory_position (p : UpperCellTrajectory L) (t : ℝ≥0) :
    torusTrajectoryPosition (upperCellPeriod L) t
        (upperCellTimeChangedTrajectory L ρ hm hρ p) =
      (upperCellChangedFlow L ρ hm hρ t p).1 :=
  rfl

@[fun_prop]
theorem continuous_upperCellTimeChangedTrajectory :
    Continuous (upperCellTimeChangedTrajectory L ρ hm hρ) := by
  apply Continuous.prodMk
  · exact continuous_fst
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change
      Continuous
        (fun q : UpperCellTrajectory L × ℝ≥0 =>
          q.1.2.1 (upperCellInverseTime L ρ hm hρ q.2 q.1))
    have hpath : Continuous (fun q : UpperCellTrajectory L × ℝ≥0 => q.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hswap : Continuous (fun q : UpperCellTrajectory L × ℝ≥0 => (q.2, q.1)) :=
      continuous_snd.prodMk continuous_fst
    have hclock :
      Continuous
        ((fun q : ℝ≥0 × UpperCellTrajectory L => upperCellInverseTime L ρ hm hρ q.1 q.2) ∘
          (fun q : UpperCellTrajectory L × ℝ≥0 => (q.2, q.1))) :=
      (continuous_upperCellInverseTime L ρ hm hρ).comp hswap
    simpa only [Function.comp_def, Function.uncurry] using
      continuous_eval.comp (hpath.prodMk hclock)

/-- The whole trajectory intertwines the changed orbit with the literal rebasing shift. -/
theorem upperCellTimeChangedTrajectory_shift (s : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellTimeChangedTrajectory L ρ hm hρ (upperCellChangedFlow L ρ hm hρ s p) =
      torusTrajectoryShift (upperCellPeriod L) s
        (upperCellTimeChangedTrajectory L ρ hm hρ p) := by
  apply Prod.ext
  · exact (upperCellTimeChangedTrajectory_position L ρ hm hρ p s).symm
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change
      p.2.1
            (upperCellInverseTime L ρ hm hρ s p +
              upperCellInverseTime L ρ hm hρ t (upperCellChangedFlow L ρ hm hρ s p)) -
          p.2.1 (upperCellInverseTime L ρ hm hρ s p) =
        p.2.1 (upperCellInverseTime L ρ hm hρ (s + t) p) -
          p.2.1 (upperCellInverseTime L ρ hm hρ s p)
    rw [upperCellInverseTime_add]

/--
The source uses the product measurable space and the window trajectory uses its Borel space.
-/
theorem measurable_upperCellTimeChangedTrajectory :
    @Measurable (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L))
      Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L))
      (upperCellTimeChangedTrajectory L ρ hm hρ) := by
  have hsource : @BorelSpace (UpperCellTrajectory L) _ Prod.instMeasurableSpace :=
    Prod.borelSpace
  exact
    (continuous_upperCellTimeChangedTrajectory L ρ hm hρ).borel_measurable.mono
      (le_of_eq hsource.measurable_eq.symm) le_rfl

variable [Fact (0 < L)]

/--
The actual probability law of the time-changed trajectory, in the existing window coordinates.
-/
def nativeUpperCellTimeChangedTrajectoryLaw (b mprime eps : ℝ) :
    Measure (TorusLiftedTrajectory (upperCellPeriod L)) :=
  @Measure.map (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L))
    Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L))
    (upperCellTimeChangedTrajectory L ρ hm hρ) (upperCellClockSourceLaw L ρ b mprime eps)

instance nativeUpperCellTimeChangedTrajectoryLaw_probability (b mprime eps : ℝ) :
    IsProbabilityMeasure (nativeUpperCellTimeChangedTrajectoryLaw L ρ hm hρ b mprime eps) :=
  (Measure.isProbabilityMeasure_map_iff
        (measurable_upperCellTimeChangedTrajectory L ρ hm hρ).aemeasurable).2
    (upperCellClockSourceLaw_probability L ρ hm hρ b mprime eps)

/-- The actual time-changed upper-cell law is stationary on the whole lifted trajectory. -/
theorem nativeUpperCellTimeChangedTrajectoryLaw_stationary (b mprime eps : ℝ) :
    TorusLiftedStationary (upperCellPeriod L)
      (nativeUpperCellTimeChangedTrajectoryLaw L ρ hm hρ b mprime eps) := by
  intro s
  let ν := upperCellClockSourceLaw L ρ b mprime eps
  let ξ := upperCellTimeChangedTrajectory L ρ hm hρ
  let R := torusTrajectoryShift (upperCellPeriod L) s
  let T := upperCellChangedFlow L ρ hm hρ s
  have hξ := measurable_upperCellTimeChangedTrajectory L ρ hm hρ
  have hR : Measurable R := (continuous_torusTrajectoryShift (upperCellPeriod L) s).measurable
  have hT :
    @MeasurePreserving (UpperCellTrajectory L) (UpperCellTrajectory L)
      Prod.instMeasurableSpace Prod.instMeasurableSpace T ν ν :=
    measurePreserving_upperCellChangedFlow L ρ hm hρ b mprime eps s
  obtain ⟨htm, htmap⟩ := hT
  have hcomp : ξ ∘ T = R ∘ ξ := funext (upperCellTimeChangedTrajectory_shift L ρ hm hρ s)
  let mapξ :
    @MeasureTheory.Measure (UpperCellTrajectory L) Prod.instMeasurableSpace →
      Measure (TorusLiftedTrajectory (upperCellPeriod L)) :=
    @Measure.map (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L))
      Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) ξ
  change (mapξ ν).map R = mapξ ν
  unfold mapξ
  rw [Measure.map_map hR hξ, ← hcomp, ← Measure.map_map hξ htm, htmap]

end C201.AppendixB
