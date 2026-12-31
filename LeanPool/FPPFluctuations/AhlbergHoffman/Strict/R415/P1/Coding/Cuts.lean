/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.CutParameter
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # First and last nominal cuts of the actual road clock

Pauses are retained: the first and last cuts need not coincide.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Strict.R415.P1

/-- The space of roads uses the measurable structure inherited from its ambient product. -/
instance : MeasurableSpace ParametrizedWalk := by
  unfold ParametrizedWalk
  infer_instance

theorem clock_monotone (R : ParametrizedWalk) : Monotone R.val.2 := R.property.2.1

theorem clock_atBot (R : ParametrizedWalk) : Tendsto R.val.2 atBot atBot := R.property.2.2.1

theorem clock_atTop (R : ParametrizedWalk) : Tendsto R.val.2 atTop atTop := R.property.2.2.2.1

theorem clock_surjective (R : ParametrizedWalk) : Function.Surjective R.val.2 :=
  R.val.2.continuous.surjective (clock_atTop R) (clock_atBot R)

theorem upperLevel_nonempty (R : ParametrizedWalk) (t : ℝ) :
    {u : ℝ | t ≤ R.val.2 u}.Nonempty := by
  obtain ⟨u, hu⟩ := clock_surjective R t
  exact ⟨u, hu.ge⟩

theorem upperLevel_bddBelow (R : ParametrizedWalk) (t : ℝ) :
    BddBelow {u : ℝ | t ≤ R.val.2 u} := by
  obtain ⟨a, ha⟩ := ((clock_atBot R).eventually (eventually_lt_atBot t)).exists
  refine ⟨a, fun u hu => le_of_not_gt fun hua => ?_⟩
  exact ((clock_monotone R hua.le).trans_lt ha).not_ge hu

theorem cutParameter_mem (R : ParametrizedWalk) (t : ℝ) :
    t ≤ R.val.2 (cutParameter R t) :=
  (isClosed_le continuous_const R.val.2.continuous).csInf_mem
    (upperLevel_nonempty R t) (upperLevel_bddBelow R t)

theorem clock_cutParameter (R : ParametrizedWalk) (t : ℝ) :
    R.val.2 (cutParameter R t) = t := by
  obtain ⟨u, hu⟩ := clock_surjective R t
  have hcut : cutParameter R t ≤ u := csInf_le (upperLevel_bddBelow R t) hu.ge
  exact le_antisymm ((clock_monotone R hcut).trans_eq hu) (cutParameter_mem R t)

theorem cutParameter_le_iff (R : ParametrizedWalk) (t u : ℝ) :
    cutParameter R t ≤ u ↔ t ≤ R.val.2 u := by
  constructor
  · intro h
    exact (cutParameter_mem R t).trans (clock_monotone R h)
  · exact csInf_le (upperLevel_bddBelow R t)

theorem lt_cutParameter_iff (R : ParametrizedWalk) (t u : ℝ) :
    u < cutParameter R t ↔ R.val.2 u < t := by
  simpa only [not_le] using (not_congr (cutParameter_le_iff R t u))

theorem cutParameter_mono (R : ParametrizedWalk) : Monotone (cutParameter R) := by
  intro a b hab
  exact (cutParameter_le_iff R a _).mpr (hab.trans (cutParameter_mem R b))

theorem measurable_clock : Measurable (fun R : ParametrizedWalk => R.val.2) :=
  measurable_snd.comp measurable_subtypeVal

theorem measurable_clock_eval (u : ℝ) : Measurable (fun R : ParametrizedWalk => R.val.2 u) :=
  (ContinuousMap.measurable_eval u).comp measurable_clock

/-- Joint measurability includes the level, rather than just each fixed cut. -/
theorem measurable_cutParameter :
    Measurable (fun x : ParametrizedWalk × ℝ => cutParameter x.1 x.2) := by
  apply measurable_of_Ioi
  intro u
  have heq : (fun x : ParametrizedWalk × ℝ => cutParameter x.1 x.2) ⁻¹' Ioi u =
      {x | x.1.val.2 u < x.2} := by
    ext x
    exact lt_cutParameter_iff x.1 x.2 u
  rw [heq]
  exact measurableSet_lt ((measurable_clock_eval u).comp measurable_fst) measurable_snd

/-- The last occurrence at or below the specified level, as used by the closed record. -/
def lastParameter (R : ParametrizedWalk) (t : ℝ) : ℝ := sSup {u : ℝ | R.val.2 u ≤ t}

theorem lowerLevel_nonempty (R : ParametrizedWalk) (t : ℝ) :
    {u : ℝ | R.val.2 u ≤ t}.Nonempty := by
  obtain ⟨u, hu⟩ := clock_surjective R t
  exact ⟨u, hu.le⟩

theorem lowerLevel_bddAbove (R : ParametrizedWalk) (t : ℝ) :
    BddAbove {u : ℝ | R.val.2 u ≤ t} := by
  obtain ⟨a, ha⟩ := ((clock_atTop R).eventually (eventually_gt_atTop t)).exists
  refine ⟨a, fun u hu => le_of_not_gt fun hau => ?_⟩
  exact (ha.trans_le (clock_monotone R hau.le)).not_ge hu

theorem lastParameter_mem (R : ParametrizedWalk) (t : ℝ) :
    R.val.2 (lastParameter R t) ≤ t :=
  (isClosed_le R.val.2.continuous continuous_const).csSup_mem
    (lowerLevel_nonempty R t) (lowerLevel_bddAbove R t)

theorem clock_lastParameter (R : ParametrizedWalk) (t : ℝ) :
    R.val.2 (lastParameter R t) = t := by
  obtain ⟨u, hu⟩ := clock_surjective R t
  have hlast : u ≤ lastParameter R t := le_csSup (lowerLevel_bddAbove R t) hu.le
  exact le_antisymm (lastParameter_mem R t) (hu.symm.trans_le (clock_monotone R hlast))

theorem le_lastParameter_iff (R : ParametrizedWalk) (t u : ℝ) :
    u ≤ lastParameter R t ↔ R.val.2 u ≤ t := by
  constructor
  · intro h
    exact (clock_monotone R h).trans (lastParameter_mem R t)
  · exact le_csSup (lowerLevel_bddAbove R t)

theorem lastParameter_lt_iff (R : ParametrizedWalk) (t u : ℝ) :
    lastParameter R t < u ↔ t < R.val.2 u := by
  simpa only [not_le] using (not_congr (le_lastParameter_iff R t u))

theorem lastParameter_mono (R : ParametrizedWalk) : Monotone (lastParameter R) := by
  intro a b hab
  exact (le_lastParameter_iff R b _).mpr ((lastParameter_mem R a).trans hab)

theorem cutParameter_le_lastParameter (R : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) :
    cutParameter R a ≤ lastParameter R b :=
  (cutParameter_le_iff R a _).mpr (hab.trans_eq (clock_lastParameter R b).symm)

theorem measurable_lastParameter :
    Measurable (fun x : ParametrizedWalk × ℝ => lastParameter x.1 x.2) := by
  apply measurable_of_Iio
  intro u
  have heq : (fun x : ParametrizedWalk × ℝ => lastParameter x.1 x.2) ⁻¹' Iio u =
      {x | x.2 < x.1.val.2 u} := by
    ext x
    exact lastParameter_lt_iff x.1 x.2 u
  rw [heq]
  exact measurableSet_lt measurable_snd ((measurable_clock_eval u).comp measurable_fst)

end AhlbergHoffman.Strict.R415.P1
