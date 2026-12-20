/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicWhitening
public import LeanPool.TwoHarmonicPrice.NativeGeneratorWeighted

/-! # Native Periodic Frontier -/

/- Only smooth periodic test functions are used on each sign of the same sample. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

theorem Circle.Periodic.window {X : Field Ω (Fin d)} {s : NativeCurrentSign}
    (u : Circle.Periodic F (P : Measure Ω) X D s) (L : D.Factor) (T : ℝ≥0) :
    ∃ J : NativeSignedWeakTorusWindow P (D.weak L) s T, J.state = onWindow T X := by
  obtain ⟨W, hW, rows⟩ := u.whiten L
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => W i t ω)
  have hc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (Z · ω) :=
    hW.cont.mono fun ω h =>
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi h)
  have h0 : ∀ᵐ ω ∂(P : Measure Ω), Z 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr hW.zero] with ω h
    ext i
    exact h i
  have hQ (i j : Fin d) :
    Martingale (fun r ω => Z r ω i * Z r ω j - (if i = j then (r : ℝ) else 0)) F
      (P : Measure Ω) :=
    by simpa only [Cross, area_eye] using! hW.cov i j
  obtain ⟨drv, gauss, cc⟩ :=
    C201.Levy.original_window_driver_of_brackets (W := Z) (F := F) (P := (P : Measure Ω))
      hW.mg hQ h0 hc T
  exact
    ⟨⟨fun r => F (closedWindowNNReal r), driver T W, drv, gauss, cc, X 0, u.ad 0,
        onWindow T X, weak_from_rows (S := L.S) (b := D.drift s) u.ad u.cont rows T⟩,
      rfl⟩

namespace Bilateral
variable {Z : Bilateral Ω d} {vis : Fin d} {G : Filtration ℝ≥0 mΩ}

/-- Both signed tests are applied to rays of the same sample at the same origin. -/
structure PeriodicModel (Z : Bilateral Ω d) (P : ProbabilityMeasure Ω) (D : Fields p)
    (vis : Fin d) (F G : Filtration ℝ≥0 mΩ) : Prop where
  angle : p vis = 2 * Real.pi
  stat : Z.Stationary p P
  markov : ∀ h : ℝ≥0, 0 < h → TorusPathMarkovAtMidpoint p (torusDurationLaw p (Z.law p P) h)
  pos : Circle.Periodic F (P : Measure Ω) (Z.ray 0) D .forward
  neg : Circle.Periodic G (P : Measure Ω) (Z.backward.ray 0) D .reversed

theorem PeriodicModel.realize (u : Z.PeriodicModel P D vis F G) (L : D.Factor) :
    ∃ J : NativeStationarySignedWeakTorus Ω Ω (Fin d) p vis,
      J.law = Z.law p P ∧ J.coefficients = D.weak L := by
  choose f hf using u.pos.window L
  choose g hg using u.neg.window L
  exact
    ⟨⟨u.angle, D.weak L, P, P, Z.seg p 0, Z.measurable_seg _ _, u.stat.stationary, u.markov,
        fun h _ => f h, fun h _ => g h, fun h _ => by rw [hf]; exact Z.bind _ _ _, fun h _ =>
        by rw [hg]; exact u.stat.reverse h⟩,
      rfl, rfl⟩

theorem PeriodicModel.native (u : Z.PeriodicModel P D vis F G) :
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

theorem PeriodicModel.epigraph (u : Z.PeriodicModel P D vis F G) :
    0 < Z.mean P D vis ∧
      ((1 - Z.corr P p vis 1) / Z.mean P D vis, (1 - Z.corr P p vis 2) / Z.mean P D vis,
          Z.rate P D / Z.mean P D vis) ∈
        frontierEpigraph := by
  obtain ⟨J, hj, hm, he⟩ := u.native
  simpa only [NativeStationarySignedWeakTorus.clockCorrelation, hj, hm, he, corr] using
    And.intro J.mobility_pos J.epigraph

/-- No uniform dimension, probability space, period, smoothness bound or mixing assumption. -/
theorem periodic_lowerFrontier {A : Type*} {f : Filter A} [NeBot f] [f.IsCountablyGenerated]
    {Ω : A → Type*} [∀ a, MeasurableSpace (Ω a)] {d : A → ℕ} {p : ∀ a, State (d a)}
    {D : ∀ a, Fields (p a)} {vis : ∀ a, Fin (d a)} {Z : ∀ a, Bilateral (Ω a) (d a)}
    {P : ∀ a, ProbabilityMeasure (Ω a)}
    {F G : ∀ a, Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω a))} {r : ℝ}
    (u : ∀ a, (Z a).PeriodicModel (P a) (D a) (vis a) (F a) (G a))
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

theorem PeriodicModel.weighted (u : Z.PeriodicModel P D vis F G) (s : ℝ≥0) :
    torusPathWeightedMoment p vis (torusDurationLaw p (Z.law p P) s) ≤
      2 * Z.mean P D vis * (s : ℝ) := by
  obtain ⟨J, hj, hm, _⟩ := u.native
  rw [← hj, ← hm]
  exact weighted_weak J s

end Bilateral
end Bridge
end C201.AppendixB.Path
