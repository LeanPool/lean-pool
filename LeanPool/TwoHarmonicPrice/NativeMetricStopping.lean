/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeBoundedStoppingFreshness

/-! # Native Metric Stopping -/

/- Extension of NativeBoundedStoppingFreshness to a metrizable future path space.
Measurability of the rounded sample uses a union of fibers, with no addition of paths. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Path.Future
section FiniteSelection
variable {Ω G : Type*} [AddCommMonoid G]

private theorem native_indicator_selection_eq_sum (A : Set Ω) (J : Ω → ℕ) (N : ℕ)
    (hJ : ∀ ω, J ω < N) (z : ℕ → Ω → G) :
    A.indicator (fun ω => z (J ω) ω) = fun ω =>
      ∑ j ∈ Finset.range N, (A ∩ {ω | J ω = j}).indicator (z j) ω := by
  classical
  funext ω
  by_cases hω : ω ∈ A
  · simp [Set.indicator, hω, eq_comm, hJ ω]
  · simp [Set.indicator, hω]

end FiniteSelection

section BoundedStopping

variable {Ω G : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace G]
  [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] (P : Measure Ω)
  [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → G) (ν : Measure G)
  [IsProbabilityMeasure ν] (hXm : ∀ t, Measurable (X t))
  (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hLaw : ∀ t, HasLaw (X t) ν P)
  (hFresh : ∀ t, Indep (F t) ((inferInstance : MeasurableSpace G).comap (X t)) P)
  (T : Ω → ℝ≥0) (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) (H : ℝ≥0)
  (hBound : ∀ ω, T ω ≤ H)

omit [TopologicalSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G] in
include hXm hT in
private theorem metric_boundedStoppingCeiling_measurable (d : ℝ≥0) (hd : 0 < d) :
    Measurable (fun ω => X (nativeStoppingCeiling d (T ω)) ω) := by
  let J (ω : Ω) : ℕ := ⌈d * T ω⌉₊
  have hCell (j : ℕ) : MeasurableSet {ω | J ω = j} := by
    have h :=
      nativeStoppingCeiling_fiber_measurable F T hT hd (A := univ) MeasurableSet.univ j
    exact F.le _ _ (by simpa only [univ_inter] using h)
  intro s hs
  have e :
    (fun ω => X (nativeStoppingCeiling d (T ω)) ω) ⁻¹' s =
      ⋃ j : ℕ, {ω | J ω = j} ∩ (X ((j : ℝ≥0) / d) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      nativeStoppingCeiling, J]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      exact hi.symm ▸ h
  rw [e]
  exact MeasurableSet.iUnion (fun j => (hCell j).inter (hXm _ hs))

omit [TopologicalSpace.MetrizableSpace G] [IsProbabilityMeasure ν] in
include hXm hLaw hFresh hBound in
private theorem metric_boundedStoppingCeiling_setIntegral {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (f : G →ᵇ ℝ) (d : ℝ≥0) (hd : 0 < d) :
    (∫ ω in A, f (X (nativeStoppingCeiling d (T ω)) ω) ∂P) = P.real A * ∫ x, f x ∂ν := by
  classical
  let J (ω : Ω) : ℕ := ⌈d * T ω⌉₊
  let N : ℕ := ⌈d * H⌉₊ + 1
  let C (j : ℕ) : Set Ω := A ∩ {ω | J ω = j}
  have hJ (ω : Ω) : J ω < N :=
    Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hBound ω) hd.le))
  have hC (j : ℕ) : MeasurableSet[F ((j : ℝ≥0) / d)] (C j) :=
    nativeStoppingCeiling_fiber_measurable F T hT hd hA j
  have hCM (j : ℕ) : MeasurableSet (C j) := F.le _ _ (hC j)
  have hAM : MeasurableSet A := hT.measurableSpace_le _ hA
  have hInt (j : ℕ) : Integrable (fun ω => f (X ((j : ℝ≥0) / d) ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp (hXm _)).aestronglyMeasurable ‖f‖
      (ae_of_all _ (fun ω => f.norm_coe_le_norm _))
  have hPartition : ∑ j ∈ Finset.range N, P.real (C j) = P.real A := by
    have heq := native_indicator_selection_eq_sum A J N hJ (fun _ _ => (1 : ℝ))
    have hi := congrArg (fun g : Ω → ℝ => ∫ ω, g ω ∂P) heq
    rw [integral_indicator hAM] at hi
    rw [integral_finsetSum _ (fun j _ => (integrable_const (1 : ℝ)).indicator (hCM j))] at hi
    simp_rw [integral_indicator (hCM _), setIntegral_const, smul_eq_mul, mul_one] at hi
    exact hi.symm
  have heq := native_indicator_selection_eq_sum A J N hJ (fun j ω => f (X ((j : ℝ≥0) / d) ω))
  have hi := congrArg (fun g : Ω → ℝ => ∫ ω, g ω ∂P) heq
  rw [integral_indicator hAM] at hi
  rw [integral_finsetSum _ (fun j _ => (hInt j).indicator (hCM j))] at hi
  calc
    _ = ∑ j ∈ Finset.range N, ∫ ω in C j, f (X ((j : ℝ≥0) / d) ω) ∂P := by
      simp_rw [integral_indicator (hCM _)] at hi
      simpa only [J, nativeStoppingCeiling] using hi
    _ = ∑ j ∈ Finset.range N, P.real (C j) * ∫ x, f x ∂ν := by
      apply Finset.sum_congr rfl
      intro j _
      rw [(hFresh _).setIntegral_eq_mul (F.le _) (hLaw _).aemeasurable (hC j)
          f.continuous.aestronglyMeasurable]
      congr 1
      exact (hLaw _).integral_comp f.continuous.aestronglyMeasurable
    _ = _ := by rw [← Finset.sum_mul, hPartition]

omit [TopologicalSpace.MetrizableSpace G] [IsProbabilityMeasure ν] in
include hXm hXc hLaw hFresh hBound in
/-- The genuine stopped-time factorization against every actual stopped-past
event.  It is obtained from finite ceiling fibers and Brownian-path continuity,
not supplied as a separate freshness or strong-Markov assumption. -/
theorem metric_boundedStopping_setIntegral {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (f : G →ᵇ ℝ) :
    (∫ ω in A, f (X (T ω) ω) ∂P) = P.real A * ∫ x, f x ∂ν := by
  have hLimit :
    ∀ᵐ ω ∂P.restrict A,
      Tendsto (fun n : ℕ => f (X (nativeStoppingCeiling (n + 1) (T ω)) ω)) atTop
        (𝓝 (f (X (T ω) ω))) := by
    filter_upwards [ae_restrict_of_ae hXc] with ω hω
    exact
      (f.continuous.tendsto _).comp
        ((hω.tendsto _).comp (nativeStoppingCeiling_tendsto (T ω)))
  have hConv :=
    tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => ‖f‖)
      (fun n =>
        (f.continuous.measurable.comp
            (metric_boundedStoppingCeiling_measurable F X hXm T hT _
              (by positivity))).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ => ae_of_all _ (fun _ => f.norm_coe_le_norm _)) hLimit
  have hConst :
    (fun n : ℕ => ∫ ω in A, f (X (nativeStoppingCeiling (n + 1) (T ω)) ω) ∂P) = fun _ =>
      P.real A * ∫ x, f x ∂ν := by
    funext n
    exact
      metric_boundedStoppingCeiling_setIntegral P F X ν hXm hLaw hFresh T hT H hBound hA f _
        (by positivity)
  simp only [Function.comp_def] at hConv
  rw [hConst] at hConv
  exact tendsto_nhds_unique hConv tendsto_const_nhds

include hXm hXc hLaw hFresh hBound in
/-- A continuous family with one fixed law and deterministic-time freshness
is fresh with that same law at every bounded native stopping time. -/
theorem metric_boundedStopping_fresh_hasLaw :
    Indep hT.measurableSpace ((inferInstance : MeasurableSpace G).comap (fun ω => X (T ω) ω))
        P ∧
      HasLaw (fun ω => X (T ω) ω) ν P := by
  have hLim :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => X (nativeStoppingCeiling (n + 1) (T ω)) ω) atTop
        (𝓝 (X (T ω) ω)) := by
    filter_upwards [hXc] with ω hω
    exact (hω.tendsto _).comp (nativeStoppingCeiling_tendsto (T ω))
  have hm : AEMeasurable (fun ω => X (T ω) ω) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n =>
        (metric_boundedStoppingCeiling_measurable F X hXm T hT _
            (by positivity)).aemeasurable)
      hLim
  have hWhole (f : G →ᵇ ℝ) : (∫ ω, f (X (T ω) ω) ∂P) = ∫ x, f x ∂ν := by
    simpa using
      metric_boundedStopping_setIntegral P F X ν hXm hXc hLaw hFresh T hT H hBound (A := univ)
        MeasurableSet.univ f
  have hlaw : HasLaw (fun ω => X (T ω) ω) ν P := by
    refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
    rw [integral_map hm f.continuous.aestronglyMeasurable]
    exact hWhole f
  refine ⟨indep_comap_of_bcf hT.measurableSpace_le hm (fun A hA f => ?_), hlaw⟩
  rw [hWhole]
  exact metric_boundedStopping_setIntegral P F X ν hXm hXc hLaw hFresh T hT H hBound hA f

end BoundedStopping
end C201.AppendixB.Path.Future
