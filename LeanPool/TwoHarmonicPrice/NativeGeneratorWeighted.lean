/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGeneratorFrontier

/-! # Native Generator Weighted -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

open InformationTheory

namespace Bilateral
variable {Z : Bilateral Ω d} {vis : Fin d} {G : Filtration ℝ≥0 mΩ}

theorem weighted_weak (J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis) (s : ℝ≥0) :
    torusPathWeightedMoment p vis (torusDurationLaw p J.law s) ≤ 2 * J.mobility * (s : ℝ) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with e | hs
  · subst s
    let P := torusDurationLaw p J.law 0
    have hz : ∀ᵐ w ∂P, torusVisibleDisplacement p vis w = 0 := by
      apply
        ae_map_iff (measurable_torusTrajectoryWindow p _ _).aemeasurable
            ((measurable_torusVisibleDisplacement p vis) (measurableSet_singleton 0)) |>.mpr
      exact ae_of_all _ fun w => by simp [torusVisibleDisplacement, torusTrajectoryWindow]
    have hr : ∀ᵐ w ∂P.map (reverseTorusLiftedPath p), torusVisibleDisplacement p vis w = 0 := by
      apply
        ae_map_iff (measurable_reverseTorusLiftedPath p).aemeasurable
            ((measurable_torusVisibleDisplacement p vis) (measurableSet_singleton 0)) |>.mpr
      filter_upwards [hz] with w hw
      simpa [torusVisibleDisplacement, reverseTorusLiftedPath, reverseLiftedPath, w.2.2] using
        hw
    rw [NNReal.coe_zero, mul_zero]
    unfold torusPathWeightedMoment
    apply le_of_eq
    apply integral_eq_zero_of_ae
    have h := ae_add_measure_iff.mpr ⟨hz, hr⟩
    filter_upwards [Measure.ae_smul_measure h (ENNReal.ofReal (1 / 2 : ℝ))] with w hw
    simp [hw]
  obtain ⟨C, c, b⟩ := J.coefficients.row_bound vis
  obtain ⟨B, hb, v⟩ := J.coefficients.drift_bound vis
  exact
    torusStationaryPath_weightedDisplacement_of_moment p vis J.law J.stationary J.markov
      (fun h hh =>
        (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J.windowKL h hh))).1)
      J.mobility B
      (fun h hh =>
        nativeStationarySignedWeakTorusWindow_moment J.probability J.trajectory
          J.trajectoryMeasurable J.stationary J.coefficients vis C c b B hb v (J.forward h hh)
          (J.forwardBinding h hh))
      s hs

theorem Model.weighted (u : Z.Model P D vis F G) (s : ℝ≥0) :
    torusPathWeightedMoment p vis (torusDurationLaw p (Z.law p P) s) ≤
      2 * Z.mean P D vis * (s : ℝ) := by
  obtain ⟨J, hj, hm, _⟩ := u.native
  rw [← hj, ← hm]
  exact weighted_weak J s

end Bilateral
end Bridge
end C201.AppendixB.Path
