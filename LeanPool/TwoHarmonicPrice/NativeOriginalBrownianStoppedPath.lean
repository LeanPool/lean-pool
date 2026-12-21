/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWienerContinuousPathLaw
public import LeanPool.TwoHarmonicPrice.NativeOriginalBrownianStopping

/-! # The full continuous Brownian future at the actual bounded stopping time

The path is constructed from one measurable continuous representative of the
whole original vector driver.  Its literal shifted-increment readback holds
at every future date on that same full-measure event.  Native finite-date
freshness supplies the whole-path law and stopped-past independence through
the actual Borel sigma algebra of native continuous paths.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace C201.AppendixB.Path

/-- Finite-date distributions determine a measure on the native continuous
vector-path space.  The proof uses projective-limit uniqueness and the exact
evaluation-generated Borel sigma algebra. -/
theorem nativeContinuousPath_measure_ext {I : Type*} [Finite I] {μ ν : Measure C(ℝ≥0, I → ℝ)}
    [IsFiniteMeasure ν]
    (h :
      ∀ S : Finset ℝ≥0,
        μ.map (nativeContinuousPathSample S) = ν.map (nativeContinuousPathSample S)) :
    μ = ν := by
  let := Fintype.ofFinite I
  let e (f : C(ℝ≥0, I → ℝ)) (t : ℝ≥0) := f t
  have he : Measurable e := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  let Q (S : Finset ℝ≥0) : Measure (S → I → ℝ) := ν.map (fun f r => f r.1)
  have hm : IsProjectiveLimit (μ.map e) Q := by
    intro S
    let tr (v : I → S → ℝ) (r : S) (i : I) := v i r
    have htr : Measurable tr :=
      Measurable.of_eval fun r =>
        Measurable.of_eval fun i => (measurable_pi_apply r).comp (measurable_pi_apply i)
    rw [Measure.map_map S.measurable_restrict he]
    calc
      _ = (μ.map (nativeContinuousPathSample S)).map tr := by
        rw [Measure.map_map htr (measurable_nativeContinuousPathSample S)]
        rfl
      _ = (ν.map (nativeContinuousPathSample S)).map tr := by rw [h S]
      _ = _ := by
        rw [Measure.map_map htr (measurable_nativeContinuousPathSample S)]
        rfl
  have hn : IsProjectiveLimit (ν.map e) Q := by
    intro S
    rw [Measure.map_map S.measurable_restrict he]
    rfl
  exact
    native_measure_eq_of_map_eq_comap nativeContinuousPath_measurableSpace_comap he
      (hm.unique hn)

/-- Chooses a continuous based version of the finite vector of Brownian motions. -/
def nativeOriginalBrownianContinuousVersion {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (W : I → ℝ≥0 → Ω → ℝ) (hW : ∀ i t, Measurable (W i t))
    (hBrown : ∀ i, IsBrownianReal (W i) P) :
    NativeContinuousBasedPathVersion P (fun t ω i => W i t ω) :=
  nativeContinuousBasedPathVersion P (fun t ω i => W i t ω)
    (fun t => Measurable.of_eval fun i => hW i t)
    (by
      have h : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => W i t ω) :=
        ae_all_iff.2 fun i => (hBrown i).cont
      filter_upwards [h] with ω hω
      exact continuous_pi hω)

/-- Literal continuous future of the one chosen whole-path representative. -/
def nativeOriginalBrownianFuturePath {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (W : I → ℝ≥0 → Ω → ℝ) (hW : ∀ i t, Measurable (W i t))
    (hBrown : ∀ i, IsBrownianReal (W i) P) (T : Ω → ℝ≥0) (ω : Ω) : C(ℝ≥0, I → ℝ) :=
  nativeContinuousFuture ((nativeOriginalBrownianContinuousVersion P W hW hBrown).path ω)
    (T ω)

theorem nativeOriginalBrownianFuturePath_readback {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) (W : I → ℝ≥0 → Ω → ℝ) (hW : ∀ i t, Measurable (W i t))
    (hBrown : ∀ i, IsBrownianReal (W i) P) (T : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∀ t i,
        nativeOriginalBrownianFuturePath P W hW hBrown T ω t i =
          W i (T ω + t) ω - W i (T ω) ω := by
  let v := nativeOriginalBrownianContinuousVersion P W hW hBrown
  filter_upwards [v.ae_good] with ω hω
  intro t i
  change (v.path ω (T ω + t) - v.path ω (T ω)) i = _
  rw [v.readback ω hω (T ω + t), v.readback ω hω (T ω)]
  simp only [Pi.sub_apply]
  abel

@[simp]
theorem nativeOriginalBrownianFuturePath_based_zero {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) (W : I → ℝ≥0 → Ω → ℝ) (hW : ∀ i t, Measurable (W i t))
    (hBrown : ∀ i, IsBrownianReal (W i) P) (T : Ω → ℝ≥0) (ω : Ω) :
    nativeOriginalBrownianFuturePath P W hW hBrown T ω 0 = 0 :=
  nativeContinuousFuture_zero _ _

theorem measurable_nativeOriginalBrownianFuturePath {Ω I : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) (W : I → ℝ≥0 → Ω → ℝ) (hW : ∀ i t, Measurable (W i t))
    (hBrown : ∀ i, IsBrownianReal (W i) P) (T : Ω → ℝ≥0) (hTm : Measurable T) :
    Measurable (nativeOriginalBrownianFuturePath P W hW hBrown T) :=
  measurable_nativeContinuousFuture.comp
    (hTm.prodMk (nativeOriginalBrownianContinuousVersion P W hW hBrown).measurable_path)

/-- The actual full continuous future path has the native Wiener path law
and is independent of the exact initially enlarged stopped-past sigma algebra. -/
theorem native_originalBrownian_boundedStopping_fullFuturePath
    {Ω E I : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E)
    (W : I → ℝ≥0 → Ω → ℝ) (hY : Measurable Y)
    (hW : ∀ i t, Measurable (W i t))
    (hInitial : IndepFun Y (fun ω i t => W i t ω) P)
    (hPaths : iIndepFun (fun i ω t => W i t ω) P)
    (hBrown : ∀ i, IsBrownianReal (W i) P)
    (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (nativeOriginalDriverFiltration Y W hY hW)
      (fun ω => (T ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (hBound : ∀ ω, T ω ≤ H) :
    Indep hT.measurableSpace
      ((inferInstance : MeasurableSpace C(ℝ≥0, I → ℝ)).comap
        (nativeOriginalBrownianFuturePath P W hW hBrown T)) P ∧
    HasLaw (nativeOriginalBrownianFuturePath P W hW hBrown T) (nativeWienerPathLaw I) P := by
  classical
  let Z := nativeOriginalBrownianFuturePath P W hW hBrown T
  have hTm : Measurable T := by
    apply measurable_of_Iic
    intro s
    exact (nativeOriginalDriverFiltration Y W hY hW).le s _
      (by simpa only [Set.preimage, Set.Iic, Set.mem_ofPred_eq,
        WithTop.coe_le_coe] using hT.measurableSet_le s)
  have hZm : Measurable Z := measurable_nativeOriginalBrownianFuturePath P W hW hBrown T hTm
  have hRead := nativeOriginalBrownianFuturePath_readback P W hW hBrown T
  have hS (S : Finset ℝ≥0) := native_originalBrownian_boundedStopping_shiftSample P Y W hY hW
    hInitial hPaths hBrown T hT H hBound S
  have hSample (S : Finset ℝ≥0) :
      (fun ω => nativeContinuousPathSample S (Z ω)) =ᵐ[P]
        (fun ω i (r : S) => W i (T ω + r.1) ω - W i (T ω) ω) := by
    filter_upwards [hRead] with ω hω
    funext i r
    exact hω r.1 i
  have hSampleLaw (S : Finset ℝ≥0) := (hS S).2.congr (hSample S)
  have hlaw : HasLaw Z (nativeWienerPathLaw I) P := by
    refine ⟨hZm.aemeasurable, nativeContinuousPath_measure_ext fun S => ?_⟩
    rw [Measure.map_map (measurable_nativeContinuousPathSample S) hZm]
    change P.map (fun ω => nativeContinuousPathSample S (Z ω)) = _
    rw [(hSampleLaw S).map_eq, (nativeWienerPathLaw_sample_hasLaw S).map_eq]
  have hProc : Indep hT.measurableSpace
      ((inferInstance : MeasurableSpace (ℝ≥0 → I → ℝ)).comap (fun ω t => Z ω t)) P := by
    apply indep_comap_process_of_bcf hT.measurableSpace_le
      (fun t => ((ContinuousMap.measurable_eval t).comp hZm).aemeasurable)
    intro A hA S f
    let g (v : I → S → ℝ) : ℝ := f (fun r i => v i r)
    have hgc : Continuous g := f.continuous.comp (continuous_pi fun r =>
      continuous_pi fun i => (continuous_apply r).comp (continuous_apply i))
    have hEq : (fun ω => f (fun r : S => Z ω r.1)) =ᵐ[P]
        (fun ω => g (fun i (r : S) => W i (T ω + r.1) ω - W i (T ω) ω)) := by
      filter_upwards [hRead] with ω hω
      congr 1
      funext r i
      exact hω r.1 i
    calc
      _ = ∫ ω in A, g (fun i (r : S) => W i (T ω + r.1) ω - W i (T ω) ω) ∂P :=
        integral_congr_ae (ae_restrict_of_ae hEq)
      _ = P.real A * ∫ ω, g (fun i (r : S) => W i (T ω + r.1) ω - W i (T ω) ω) ∂P :=
        (hS S).1.setIntegral_eq_mul hT.measurableSpace_le (hS S).2.aemeasurable hA
          hgc.aestronglyMeasurable
      _ = _ := congrArg (P.real A * ·) (integral_congr_ae hEq.symm)
  refine ⟨?_, hlaw⟩
  have hσ : (inferInstance : MeasurableSpace C(ℝ≥0, I → ℝ)).comap Z =
      (inferInstance : MeasurableSpace (ℝ≥0 → I → ℝ)).comap (fun ω t => Z ω t) := by
    rw [← nativeContinuousPath_measurableSpace_comap, MeasurableSpace.comap_comp]
    rfl
  rw [hσ]
  exact hProc

end C201.AppendixB.Path
