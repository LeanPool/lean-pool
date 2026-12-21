/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorElapsed
public import LeanPool.TwoHarmonicPrice.NativeUpperCellClockPast

/-! # Native Selector Stopped Law -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

/-- The operational filtration stopped at the inverse physical clock for each time. -/
def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (World ι))
    where
  seq t := (τ_stop R t).measurableSpace
  mono' := by
    intro s t h
    apply IsStoppingTime.measurableSpace_mono
    intro x
    exact
      WithTop.coe_le_coe.mpr
        ((τ_le R s _ _).mpr (le_trans (show (s : ℝ) ≤ t from h) ((τ_le R t _ x).mp le_rfl)))
  le' t := (τ_stop R t).measurableSpace_le

/-- The lifted displacement at the inverse clock for the given physical time. -/
def move (t : ℝ≥0) (x : World ι) :=
  displacement R (τ R t x) x
/-- The physical position of the time-changed selector process. -/
def location (t : ℝ≥0) (x : World ι) :=
  origin (process R t x)
/-- The future noise increments after the inverse physical clock time. -/
def resume (t : ℝ≥0) (x : World ι) :=
  tail R (τ R t x) x

theorem move_ad (t : ℝ≥0) : Measurable[filtration R t] (move R t) := by
  apply
    native_adaptedContinuous_stopped_measurable (history R) (displacement R) _ _ (τ R t)
      (τ_stop R t)
  · intro s
    have m : Measurable (displacement R s) :=
      ((disp_cont R).comp (continuous_const.prodMk continuous_id)).measurable
    have p : Measurable[history R s] (past R s) := Measurable.of_comap_le le_rfl
    have e : displacement R s = displacement R s ∘ past R s :=
      funext fun _ => (disp_past R le_rfl _).symm
    rw [e]
    exact m.comp p
  · intro x
    exact
      (disp_cont R).comp (f := fun r : ℝ≥0 => (r, x)) (continuous_id.prodMk continuous_const)

theorem origin_ad (t : ℝ≥0) : Measurable[filtration R t] (origin (ι := ι)) := by
  have m : Measurable[history R 0] (past R 0) := Measurable.of_comap_le le_rfl
  have h : Measurable[history R 0] (origin (ι := ι)) :=
    (origin_law (ι := ι)).measurable.comp (f := past R 0) m
  exact
    h.mono
      ((τ_stop R t).le_measurableSpace_of_const_le (i := 0)
        (fun _ => WithTop.coe_le_coe.mpr bot_le))
      le_rfl

theorem loc_eq (t : ℝ≥0) (x : World ι) : location R t x = origin x + projectPt (move R t x) :=
  op_pos R _ x

theorem loc_ad (t : ℝ≥0) : Measurable[filtration R t] (location R t) := by
  simp_rw [funext (loc_eq R t)]
  have a := origin_ad R t
  have b := projectPt_law.measurable.comp (move_ad R t)
  exact ((a.fst.fst.add b.fst.fst).prodMk (a.fst.snd.add b.fst.snd)).prodMk (a.snd.add b.snd)

theorem restart (h : IsProbabilityMeasure R.ν) (t : ℝ≥0) :
    Indep (filtration R t) (MeasurableSpace.comap (resume R t) inferInstance) R.ν ∧
      HasLaw (resume R t) (fresh ι) R.ν := by
  have law (s : ℝ≥0) : HasLaw (tail R s) (fresh ι) R.ν := by
    let a := (fixed_split R s)
    exact (measurePreserving_snd.comp a).hasLaw
  have hi (s : ℝ≥0) : IndepFun (past R s) (tail R s) R.ν := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (pm R s).aemeasurable (tm R s).aemeasurable,
      (law s).map_eq]
    exact (fixed_split R s).map_eq
  refine
    Future.metric_boundedStopping_fresh_hasLaw R.ν (history R) (tail R) (fresh ι) (tm R)
      (ae_of_all _ fun _ => (tail_cont R).comp (continuous_id.prodMk continuous_const)) law hi
      (τ R t) (τ_stop R t) ((t : ℝ) / (R.B.floor * R.B.lo)).toNNReal ?_
  intro x
  apply NNReal.coe_le_coe.mp
  exact
    (inverseTime_le_div (op R) (speed R) (mul_pos R.B.hp R.B.hl)
          (fun z => R.B.density_lower ((R.γ, R.p), z)) t x).trans
      (Real.le_coe_toNNReal _)
end Restart
end C201.AppendixB.Selector.Common
