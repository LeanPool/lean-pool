/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkDilation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFarIncrementTail

/-! Joint bulk scaling and increment transport, Brownian tail route Step 5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem measurable_bulk_dilation (n : ℕ+) (a : ℝ) (ha : 0 < a) :
    Measurable (fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i =>
      rectanglePathDilation a ha (g i)) :=
  measurable_pi_iff.mpr fun i =>
    (((ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (NNReal.mk a ha.le) ^ 2 * t,
        continuous_const.mul continuous_id⟩).const_smul a⁻¹).measurable).comp
      (measurable_pi_apply i)

/-- The two bulk values have a shared parabolic scaling law (Brownian tail route Step 5). -/
theorem shortExit_bulk_two_time_map_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T H : ℝ≥0) :
    (rectangleBrownianInputLaw n P).map
      (fun g => (shortExitBulkValue n 0 T zero_le g, shortExitBulkValue n 0 (T + H) zero_le g)) =
    (rectangleBrownianInputLaw n P).map
      (fun g => (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a)) := by
  let F := fun g => (shortExitBulkValue n 0 T zero_le g,
    shortExitBulkValue n 0 (T + H) zero_le g)
  let D := fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i => rectanglePathDilation a ha (g i)
  have hF : Measurable F := (measurable_shortExitBulkValue n 0 T zero_le).prodMk
    (measurable_shortExitBulkValue n 0 (T + H) zero_le)
  have hD : Measurable D := measurable_bulk_dilation n a ha
  -- Push the common input law forward through the joint readout.
  have hm := congrArg (fun μ => μ.map F) (shortExit_brownian_input_map_dilate n a ha P hB hind)
  rw [Measure.map_map hF hD] at hm
  -- Deterministic scaling identifies both coordinates on the same path.
  have he : F ∘ D = fun g => (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
      shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a) := by
    funext g
    exact Prod.ext (shortExitBulkValue_dilate n a ha T g) (shortExitBulkValue_dilate n a ha (T + H)
      g)
  rw [he] at hm
  exact hm.symm

private theorem bulk_event_transport (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T H : ℝ≥0) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    (rectangleBrownianInputLaw n P).real
      {g | (shortExitBulkValue n 0 T zero_le g, shortExitBulkValue n 0 (T + H) zero_le g) ∈ s} =
    (rectangleBrownianInputLaw n P).real
      {g | (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a) ∈ s} := by
  have hF := (measurable_shortExitBulkValue n 0 T zero_le).prodMk
    (measurable_shortExitBulkValue n 0 (T + H) zero_le)
  have hG := ((measurable_shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le).div_const
    a).prodMk
    ((measurable_shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le).div_const a)
  have he := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real s)
    (shortExit_bulk_two_time_map_dilate n a ha P hB hind T H)
  simp only [measureReal_def, Measure.map_apply hF hs, Measure.map_apply hG hs] at he
  exact he

/-- Weak bulk increment events transport under parabolic scaling (Brownian tail route Step 5). -/
theorem shortExit_bulk_increment_ge_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T H : ℝ≥0) (d m : ℝ) :
    (rectangleBrownianInputLaw n P).real {g | m ≤ |shortExitBulkValue n 0 (T + H) zero_le g -
      shortExitBulkValue n 0 T zero_le g - d|} =
    (rectangleBrownianInputLaw n P).real {g | a * m ≤ |shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2
      * (T + H)) zero_le g - shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d|}
      := by
  have hs : MeasurableSet {p : ℝ × ℝ | m ≤ |p.2 - p.1 - d|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((measurable_snd.sub
      measurable_fst).sub measurable_const))
  have he := bulk_event_transport n a ha P hB hind T H _ hs
  have hset : {g | (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
      shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a) ∈
      {p : ℝ × ℝ | m ≤ |p.2 - p.1 - d|}} =
      {g | a * m ≤ |shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d|} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    have hx : shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a - d =
        (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d) / a := by
      field_simp [ha.ne']
    rw [hx, abs_div, abs_of_pos ha]
    simpa only [mul_comm] using (le_div_iff₀ ha)
  rw [← hset]
  exact he

/-- Strict bulk increment events transport under parabolic scaling (Brownian tail route Step 5). -/
theorem shortExit_bulk_increment_gt_dilate (n : ℕ+) (a : ℝ) (ha : 0 < a)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T H : ℝ≥0) (d m : ℝ) :
    (rectangleBrownianInputLaw n P).real {g | m < |shortExitBulkValue n 0 (T + H) zero_le g -
      shortExitBulkValue n 0 T zero_le g - d|} =
    (rectangleBrownianInputLaw n P).real {g | a * m < |shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2
      * (T + H)) zero_le g - shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d|}
      := by
  have hs : MeasurableSet {p : ℝ × ℝ | m < |p.2 - p.1 - d|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_snd.sub
      measurable_fst).sub measurable_const))
  have he := bulk_event_transport n a ha P hB hind T H _ hs
  have hset : {g | (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
      shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a) ∈
      {p : ℝ × ℝ | m < |p.2 - p.1 - d|}} =
      {g | a * m < |shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d|} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    have hx : shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g / a -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a - d =
        (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + H)) zero_le g -
        shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g - a * d) / a := by
      field_simp [ha.ne']
    rw [hx, abs_div, abs_of_pos ha]
    simpa only [mul_comm] using (lt_div_iff₀ ha)
  rw [← hset]
  exact he

end PathLaws.DL
end
