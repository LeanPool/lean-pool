/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePriceGenerator

/-! # Native Price Lower -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

namespace GeneratorLaw
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d} {vis : Fin d}
  (A : GeneratorLaw Ω p vis)

theorem native :
    ∃ J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis,
      J.law = A.law ∧ J.mobility = A.m ∧ J.energy = A.σ := by
  obtain ⟨L⟩ := A.D.factor_exists
  obtain ⟨J, hj, hc⟩ := A.weak L
  have read (f : LiftedPathTorus p → ℝ) (hf : Continuous f) :
    (∫ q, f q ∂J.stationaryLaw) =
      ∫ a, f (liftedPathTorusQuotient p (A.X 0 a)) ∂(A.P : Measure Ω) := by
    have mf : Measurable (Prod.fst : TorusLiftedTrajectory p → _) := continuous_fst.measurable
    rw [NativeStationarySignedWeakTorus.stationaryLaw, hj, law, Measure.map_map mf A.meas,
      integral_map (mf.comp A.meas).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [A.bind 0] with a ha
    exact congrArg f ha.1.symm
  refine ⟨J, hj, ?_, ?_⟩
  · rw [NativeStationarySignedWeakTorus.mobility, hc,
      NativeWeakTorusCoefficients.meanMobility, nativeStationaryRowMobility,
      read (fun x => ∑ j, ((A.D.weak L).row vis x j) ^ 2)
        (by
          exact continuous_finsetSum _ fun j _ => ((A.D.weak L).continuous_row vis j).pow 2)]
    apply integral_congr_ae
    refine ae_of_all _ fun a => ?_
    simp only [NativeWeakTorusCoefficients.row_quotient, Fields.weak]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrArg (fun A : Mat d => A vis vis) (L.eq (A.X 0 a))
  · have c :=
      continuous_nativeEulerTorusMobilityEnergy p A.D.v L.S A.D.vper L.sp
        (continuous_nativeEulerMobilityEnergy _ _ (fun i => (A.D.vc i).continuous)
          (fun i j => (L.sc i j).continuous) (fun x => by rw [L.eq]; exact A.D.mp _))
    rw [NativeStationarySignedWeakTorus.energy, hc, NativeWeakTorusCoefficients.meanEnergy,
      Fields.weak]
    change (∫ q, nativeEulerTorusMobilityEnergy p A.D.v L.S q ∂J.stationaryLaw) = _
    rw [read _ c]
    simp only [nativeEulerTorusMobilityEnergy_quotient p A.D.v L.S A.D.vper L.sp,
      nativeEulerMobilityEnergy, L.eq, σ]

theorem epigraph :
    0 < A.m ∧ ((1 - A.C 1) / A.m, (1 - A.C 2) / A.m, A.σ / A.m) ∈ frontierEpigraph := by
  obtain ⟨J, hj, hm, he⟩ := A.native
  simpa only [NativeStationarySignedWeakTorus.clockCorrelation, hj, hm, he, C] using
    And.intro J.mobility_pos J.epigraph

theorem weighted (s : ℝ≥0) :
    torusPathWeightedMoment p vis (torusDurationLaw p A.law s) ≤ 2 * A.m * (s : ℝ) := by
  obtain ⟨J, hj, hm, _⟩ := A.native
  rw [← hj, ← hm]
  exact Bilateral.weighted_weak J s

open InformationTheory in
theorem entropy (h : ℝ≥0) (hh : 0 < h) :
    klDiv (torusDurationLaw p A.law h)
        ((torusDurationLaw p A.law h).map (reverseTorusLiftedPath p)) ≤
      ENNReal.ofReal (A.σ * (h : ℝ)) := by
  obtain ⟨J, hj, _, he⟩ := A.native
  rw [← hj, ← he]
  exact J.windowKL h hh

end GeneratorLaw

end C201.AppendixB
