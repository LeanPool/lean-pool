/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeBilateralStationary

/-! # Native Generator Frontier -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

namespace Bilateral
variable {Z : Bilateral Ω d} {vis : Fin d} {G : Filtration ℝ≥0 mΩ}

/-- Averages the visible diagonal mobility against the time-zero sample law. -/
def mean (Z : Bilateral Ω d) (P : ProbabilityMeasure Ω) (D : Fields p) (vis : Fin d) :=
  ∫ ω, D.M (Z.X 0 ω) vis vis ∂(P : Measure Ω)

/-- Averages the stationary current cost in the inverse mobility at time zero. -/
def rate (Z : Bilateral Ω d) (P : ProbabilityMeasure Ω) (D : Fields p) :=
  ∫ ω,
    let x := Z.X 0 ω
    dotProduct (D.v x) ((D.M x)⁻¹.mulVec (D.v x)) ∂(P : Measure Ω)

/-- The visible duration-clock correlation of the stationary lifted path law. -/
abbrev corr (Z : Bilateral Ω d) (P : ProbabilityMeasure Ω) (p : State d) (vis : Fin d) :=
  torusDurationClockCorrelation p vis (Z.law p P)

theorem Model.native (u : Z.Model P D vis F G) :
    ∃ J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis,
      J.law = Z.law p P ∧ J.mobility = Z.mean P D vis ∧ J.energy = Z.rate P D := by
  obtain ⟨L⟩ := D.factor_exists
  obtain ⟨J, hj, hc⟩ := u.realize L
  have read (f : LiftedPathTorus p → ℝ) (hf : Continuous f) :
    (∫ q, f q ∂J.stationaryLaw) =
      ∫ ω, f (liftedPathTorusQuotient p (Z.X 0 ω)) ∂(P : Measure Ω) := by
    have mf : Measurable (Prod.fst : TorusLiftedTrajectory p → _) := continuous_fst.measurable
    rw [NativeStationarySignedWeakTorus.stationaryLaw, hj, law,
      Measure.map_map mf (Z.measurable_seg _ _),
      integral_map (mf.comp (Z.measurable_seg _ _)).aemeasurable hf.aestronglyMeasurable]
    rfl
  refine ⟨J, hj, ?_, ?_⟩
  · rw [NativeStationarySignedWeakTorus.mobility, hc,
      NativeWeakTorusCoefficients.meanMobility, nativeStationaryRowMobility,
      read (fun x => ∑ j, ((D.weak L).row vis x j) ^ 2)
        (by exact continuous_finsetSum _ fun j _ => ((D.weak L).continuous_row vis j).pow 2)]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    simp only [NativeWeakTorusCoefficients.row_quotient, Fields.weak]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrArg (fun A : Mat d => A vis vis) (L.eq (Z.X 0 ω))
  · have c :=
      continuous_nativeEulerTorusMobilityEnergy p D.v L.S D.vper L.sp
        (continuous_nativeEulerMobilityEnergy _ _ (fun i => (D.vc i).continuous)
          (fun i j => (L.sc i j).continuous) (fun x => by rw [L.eq]; exact D.mp _))
    rw [NativeStationarySignedWeakTorus.energy, hc, NativeWeakTorusCoefficients.meanEnergy,
      Fields.weak]
    change (∫ q, nativeEulerTorusMobilityEnergy p D.v L.S q ∂J.stationaryLaw) = _
    rw [read _ c]
    simp only [nativeEulerTorusMobilityEnergy_quotient p D.v L.S D.vper L.sp,
      nativeEulerMobilityEnergy, L.eq, rate]

theorem Model.epigraph (u : Z.Model P D vis F G) :
    0 < Z.mean P D vis ∧
      ((1 - Z.corr P p vis 1) / Z.mean P D vis, (1 - Z.corr P p vis 2) / Z.mean P D vis,
          Z.rate P D / Z.mean P D vis) ∈
        frontierEpigraph := by
  obtain ⟨J, hj, hm, he⟩ := u.native
  simpa only [NativeStationarySignedWeakTorus.clockCorrelation, hj, hm, he, corr] using
    And.intro J.mobility_pos J.epigraph

/-- No uniform dimension, probability space, period, smoothness bound or mixing assumption. -/
theorem generator_lowerFrontier {A : Type*} {f : Filter A} [NeBot f] [f.IsCountablyGenerated]
    {Ω : A → Type*} [∀ a, MeasurableSpace (Ω a)] {d : A → ℕ} {p : ∀ a, State (d a)}
    {D : ∀ a, Fields (p a)} {vis : ∀ a, Fin (d a)} {Z : ∀ a, Bilateral (Ω a) (d a)}
    {P : ∀ a, ProbabilityMeasure (Ω a)}
    {F G : ∀ a, Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω a))} {r : ℝ}
    (u : ∀ a, (Z a).Model (P a) (D a) (vis a) (F a) (G a))
    (hm : Tendsto (fun a => (Z a).mean (P a) (D a) (vis a)) f (𝓝 0))
    (h₁ :
      ∀ᶠ a in f, (Z a).corr (P a) (p a) (vis a) 1 = (1 + (Z a).mean (P a) (D a) (vis a))⁻¹)
    (h₂ :
      Tendsto
        (fun a => (1 - (Z a).corr (P a) (p a) (vis a) 2) / (Z a).mean (P a) (D a) (vis a)) f
        (𝓝 r)) :
    lowerFrontier r ≤
      liminf
        (fun a => ENNReal.ofReal ((Z a).rate (P a) (D a) / (Z a).mean (P a) (D a) (vis a)))
        f :=
  lowerFrontier_le_liminf_normalized_cost hm (Eventually.of_forall fun a => (u a).epigraph.1)
    h₁ h₂ (Eventually.of_forall fun a => (u a).epigraph.2)

end Bilateral
end Bridge
end C201.AppendixB.Path
