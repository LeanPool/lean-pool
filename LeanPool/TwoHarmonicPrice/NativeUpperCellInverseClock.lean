/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryUpperCellLaw
public import LeanPool.TwoHarmonicPrice.OneSidedStationarySpeedChange

/-! # The actual positive inverse clock and hidden-coordinate density -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction NNReal

namespace C201.AppendixB.SpeedChange.OneSided

variable {Ω : Type*} [TopologicalSpace Ω] (φ : Flow ℝ≥0 Ω) (ρ : Ω →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
  (hρ : ∀ x, m ≤ ρ x)

@[simp]
theorem inverseTime_zero (x : Ω) : inverseTime φ ρ hm hρ 0 x = 0 := by
  apply NNReal.eq
  change (liftedIso φ ρ hm hρ (0, x)).symm 0 = 0
  exact
    (congrArg (liftedIso φ ρ hm hρ (0, x)).symm (liftedIso_zero φ ρ hm hρ (0, x)).symm).trans
      (OrderIso.symm_apply_apply _ _)

/-- Every nonnegative old time is reached by the inverse clock. -/
theorem inverseTime_surjective (x : Ω) :
    Function.Surjective (fun t => inverseTime φ ρ hm hρ t x) := by
  intro r
  let A := liftedIso φ ρ hm hρ (0, x)
  have hA : 0 ≤ A (r : ℝ) := (liftedIso_zero φ ρ hm hρ (0, x)).ge.trans (A.monotone r.2)
  exact ⟨⟨A (r : ℝ), hA⟩, NNReal.eq (A.symm_apply_apply (r : ℝ))⟩

/-- Restarting the positive inverse clock gives exactly the whole elapsed old time. -/
theorem inverseTime_add_cocycle (s t : ℝ≥0) (x : Ω) :
    inverseTime φ ρ hm hρ (s + t) x =
      inverseTime φ ρ hm hρ s x + inverseTime φ ρ hm hρ t (changedFlow φ ρ hm hρ s x) := by
  let F := liftedFlow φ ρ hm hρ
  let p := F (s : ℝ) (0, x)
  have htime (u : ℝ≥0) : (F (u : ℝ) (0, x)).1 = (inverseTime φ ρ hm hρ u x : ℝ) := by
    change
      (liftedIso φ ρ hm hρ (0, x)).symm (u : ℝ) + 0 =
        (liftedIso φ ρ hm hρ (0, x)).symm (u : ℝ)
    exact add_zero _
  have hp : 0 ≤ p.1 := (htime s).symm ▸ (inverseTime φ ρ hm hρ s x).2
  have hrestart : (F (t : ℝ) p).1 = (inverseTime φ ρ hm hρ t (evaluation φ p) : ℝ) + p.1 := by
    change
      (liftedIso φ ρ hm hρ p).symm (t : ℝ) + p.1 =
        (liftedIso φ ρ hm hρ (0, evaluation φ p)).symm (t : ℝ) + p.1
    rw [inv_at_future φ ρ hm hρ p hp t]
  have hstate : evaluation φ p = changedFlow φ ρ hm hρ s x := liftedFlow_origin φ ρ hm hρ x s
  apply NNReal.eq
  rw [NNReal.coe_add, ← htime (s + t), NNReal.coe_add, add_comm (s : ℝ) (t : ℝ), Flow.map_add,
    hrestart, hstate]
  change (inverseTime φ ρ hm hρ t (changedFlow φ ρ hm hρ s x) : ℝ) + (F (s : ℝ) (0, x)).1 = _
  rw [htime, add_comm]

end C201.AppendixB.SpeedChange.OneSided

namespace C201.AppendixB

-- The time change uses the product law from the stationary construction.
attribute [local instance high] Prod.instMeasurableSpace

variable (L : ℝ)

/-- The actual hidden component of the native torus start. -/
def upperCellHiddenStart : C(UpperCellTrajectory L, AddCircle L) :=
  ⟨fun p => p.1 (1 : Fin 2), (continuous_apply (1 : Fin 2)).comp continuous_fst⟩

/-- Lift the prescribed hidden-circle density to the full physical base path. -/
def upperCellPathDensity (ρ : AddCircle L →ᵇ ℝ) : UpperCellTrajectory L →ᵇ ℝ :=
  ρ.compContinuous (upperCellHiddenStart L)

@[simp]
theorem upperCellPathDensity_apply (ρ : AddCircle L →ᵇ ℝ) (p : UpperCellTrajectory L) :
    upperCellPathDensity L ρ p = ρ (p.1 (1 : Fin 2)) :=
  rfl

variable (ρ : AddCircle L →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ y, m ≤ ρ y)

/-- Actual old time as a function of the new time and the full base path. -/
def upperCellInverseTime : ℝ≥0 → UpperCellTrajectory L → ℝ≥0 :=
  SpeedChange.OneSided.inverseTime (upperCellPhysicalFlow L) (upperCellPathDensity L ρ) hm
    (fun p => hρ (upperCellHiddenStart L p))

/-- The actual positive-clock orbit on the full physical base path space. -/
def upperCellChangedFlow : Flow ℝ≥0 (UpperCellTrajectory L) :=
  SpeedChange.OneSided.changedFlow (upperCellPhysicalFlow L) (upperCellPathDensity L ρ) hm
    (fun p => hρ (upperCellHiddenStart L p))

@[simp]
theorem upperCellChangedFlow_apply (t : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellChangedFlow L ρ hm hρ t p =
      upperCellPhysicalFlow L (upperCellInverseTime L ρ hm hρ t p) p :=
  rfl

@[simp]
theorem upperCellInverseTime_zero (p : UpperCellTrajectory L) :
    upperCellInverseTime L ρ hm hρ 0 p = 0 :=
  SpeedChange.OneSided.inverseTime_zero _ _ hm (fun p => hρ (upperCellHiddenStart L p)) p

theorem upperCellInverseTime_add (s t : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellInverseTime L ρ hm hρ (s + t) p =
      upperCellInverseTime L ρ hm hρ s p +
        upperCellInverseTime L ρ hm hρ t (upperCellChangedFlow L ρ hm hρ s p) :=
  SpeedChange.OneSided.inverseTime_add_cocycle _ _ hm (fun p => hρ (upperCellHiddenStart L p))
    s t p

theorem continuous_upperCellInverseTime :
    Continuous
      (fun q : ℝ≥0 × UpperCellTrajectory L => upperCellInverseTime L ρ hm hρ q.1 q.2) :=
  SpeedChange.OneSided.inverseTime_continuous _ _ hm (fun p => hρ (upperCellHiddenStart L p))

/-- The clock integral at the actual inverse equals the requested new time. -/
theorem upperCellInverseTime_clock (t : ℝ≥0) (p : UpperCellTrajectory L) :
    (∫ u in 0..(upperCellInverseTime L ρ hm hρ t p : ℝ),
        upperCellPathDensity L ρ (upperCellPhysicalFlow L u.toNNReal p)) =
      (t : ℝ) :=
  SpeedChange.OneSided.inverseTime_clock _ _ hm (fun p => hρ (upperCellHiddenStart L p)) t p

/-- An inverse-time threshold is tested using only the old path up to that threshold. -/
theorem upperCellInverseTime_le_iff (t r : ℝ≥0) (p : UpperCellTrajectory L) :
    upperCellInverseTime L ρ hm hρ t p ≤ r ↔
      (t : ℝ) ≤
        ∫ u in 0..(r : ℝ), upperCellPathDensity L ρ (upperCellPhysicalFlow L u.toNNReal p) :=
  SpeedChange.OneSided.inverseTime_le_iff _ _ hm (fun p => hρ (upperCellHiddenStart L p)) t r
    p

/-- The finite bound needed for bounded stopping at any fixed new time. -/
theorem upperCellInverseTime_le_div (t : ℝ≥0) (p : UpperCellTrajectory L) :
    (upperCellInverseTime L ρ hm hρ t p : ℝ) ≤ (t : ℝ) / m :=
  SpeedChange.OneSided.inverseTime_le_div _ _ hm (fun p => hρ (upperCellHiddenStart L p)) t p

variable [Fact (0 < L)]

/-- The genuine density-tilted law on the full path before applying the inverse clock. -/
def upperCellClockSourceLaw (b mprime eps : ℝ) : Measure (UpperCellTrajectory L) :=
  SpeedChange.normalizedDensityMeasure (upperCellPathDensity L ρ)
    (nativeUpperCellStationaryLaw L b mprime eps)

include hm hρ in
theorem upperCellClockSourceLaw_probability (b mprime eps : ℝ) :
    IsProbabilityMeasure (upperCellClockSourceLaw L ρ b mprime eps) :=
  SpeedChange.normalizedDensityMeasure_probability (upperCellPathDensity L ρ) hm
    (fun p => hρ (upperCellHiddenStart L p)) (nativeUpperCellStationaryLaw L b mprime eps)

/-- Every new-time shift preserves the actual density-tilted physical base. -/
theorem measurePreserving_upperCellChangedFlow (b mprime eps : ℝ) (t : ℝ≥0) :
    MeasurePreserving (upperCellChangedFlow L ρ hm hρ t)
      (upperCellClockSourceLaw L ρ b mprime eps) (upperCellClockSourceLaw L ρ b mprime eps) :=
  SpeedChange.OneSided.measurePreserving_changedFlow (upperCellPhysicalFlow L)
    (upperCellPathDensity L ρ) hm (fun p => hρ (upperCellHiddenStart L p))
    (nativeUpperCellStationaryLaw L b mprime eps)
    (measurePreserving_nativeUpperCellPhysicalFlow L b mprime eps) t

end C201.AppendixB
