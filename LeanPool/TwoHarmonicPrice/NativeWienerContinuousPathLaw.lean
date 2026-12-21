/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeContinuousBasedPath
public import LeanPool.TwoHarmonicPrice.NativeScalarBrownianPathLaw
public import Mathlib.Probability.Independence.Basic

/-! # The native finite-dimensional Wiener law on the full half-line

This is a pushforward from the checked canonical scalar Brownian construction,
using a measurable continuous-path representative and a finite product of the
original canonical probability spaces.  The target is the genuine compact-open
`C(ℝ≥0, I → ℝ)` Borel space, with all paths based at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace C201.AppendixB.Path

/-- The literal finite-coordinate evaluation of a native vector path. -/
def nativeContinuousPathSample {I : Type*} (S : Finset ℝ≥0) (f : C(ℝ≥0, I → ℝ)) (i : I)
    (r : S) : ℝ :=
  f r.1 i

theorem measurable_nativeContinuousPathSample {I : Type*} [Finite I] (S : Finset ℝ≥0) :
    Measurable (nativeContinuousPathSample (I := I) S) :=
  Measurable.of_eval fun i =>
    Measurable.of_eval fun r =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval r.1)

/-- One independent canonical scalar path per original finite driver coordinate. -/
def nativeCanonicalVectorPath {I : Type*} (ω : I → ScalarBrownianPath) : C(ℝ≥0, I → ℝ) :=
  ⟨fun t i => (ω i).1 t, continuous_pi fun i => (ω i).1.continuous⟩

theorem measurable_nativeCanonicalVectorPath {I : Type*} [Finite I] :
    Measurable (nativeCanonicalVectorPath (I := I)) := by
  let := Fintype.ofFinite I
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact
    Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval t).comp
        (measurable_subtype_coe.comp (measurable_pi_apply i))

theorem nativeCanonicalVectorPath_based_zero {I : Type*} (ω : I → ScalarBrownianPath) :
    nativeCanonicalVectorPath ω 0 = 0 := by
  funext i
  exact (ω i).2

/-- The actual Wiener path measure, on native continuous paths rather than
on an assumed future-law certificate. -/
def nativeWienerPathLaw (I : Type*) [Fintype I] : Measure C(ℝ≥0, I → ℝ) :=
  (Measure.pi fun _ : I => nativeScalarBrownianPathLaw).map nativeCanonicalVectorPath

instance nativeWienerPathLaw_isProbability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (nativeWienerPathLaw I) := by
  unfold nativeWienerPathLaw
  infer_instance

theorem nativeCanonicalVectorPath_sample_hasLaw {I : Type*} [Fintype I] (S : Finset ℝ≥0) :
    HasLaw (fun ω => nativeContinuousPathSample S (nativeCanonicalVectorPath ω))
      (Measure.pi fun _ : I => BrownianReal.projectiveFamily S)
      (Measure.pi fun _ : I => nativeScalarBrownianPathLaw) := by
  have hm : Measurable (fun ω : ScalarBrownianPath => fun r : S => ω.1 r.1) :=
    Measurable.of_eval fun r =>
      (ContinuousMap.measurable_eval r.1).comp measurable_subtype_coe
  have hind :
    iIndepFun (fun (i : I) (ω : I → ScalarBrownianPath) (r : S) => (ω i).1 r.1)
      (Measure.pi fun _ : I => nativeScalarBrownianPathLaw) :=
    iIndepFun_pi (fun _ => hm.aemeasurable)
  exact
    hind.hasLaw_pi fun i =>
      (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw S).fun_comp
        (measurePreserving_eval (fun _ : I => nativeScalarBrownianPathLaw) i).hasLaw

/-- Exact Brownian finite-dimensional readback of the native Wiener measure. -/
theorem nativeWienerPathLaw_sample_hasLaw {I : Type*} [Fintype I] (S : Finset ℝ≥0) :
    HasLaw (nativeContinuousPathSample (I := I) S)
      (Measure.pi fun _ : I => BrownianReal.projectiveFamily S) (nativeWienerPathLaw I) := by
  refine ⟨(measurable_nativeContinuousPathSample S).aemeasurable, ?_⟩
  rw [nativeWienerPathLaw,
    Measure.map_map (measurable_nativeContinuousPathSample S)
      measurable_nativeCanonicalVectorPath]
  exact (nativeCanonicalVectorPath_sample_hasLaw S).map_eq

/-- The native law is concentrated on paths based at zero. -/
theorem nativeWienerPathLaw_based_zero {I : Type*} [Fintype I] :
    ∀ᵐ f ∂nativeWienerPathLaw I, f 0 = 0 := by
  rw [nativeWienerPathLaw]
  apply
    (ae_map_iff measurable_nativeCanonicalVectorPath.aemeasurable
        ((isClosed_eq (by fun_prop) continuous_const).measurableSet)).2
  exact ae_of_all _ nativeCanonicalVectorPath_based_zero

end C201.AppendixB.Path
