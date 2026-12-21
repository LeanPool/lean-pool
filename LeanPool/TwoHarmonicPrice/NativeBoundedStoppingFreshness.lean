/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Independence.BoundedContinuousFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # A bounded stopping-time freshness theorem from deterministic freshness

This module proves the finite-range partition and continuous-limit argument.
The stopping-time sigma algebra is Mathlib's actual `IsStoppingTime.measurableSpace`.
No strong Markov certificate is an input.  The ceiling approximants need not
themselves be packaged as stopping times: each of their actual fibers, after
intersection with an event in the stopped past, is measurable at its grid date.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction BigOperators

namespace C201.AppendixB.Path

section Mesh

/-- Rational ceiling of a native nonnegative time on mesh `1 / d`. -/
def nativeStoppingCeiling (d : ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  (⌈d * t⌉₊ : ℝ≥0) / d

theorem le_nativeStoppingCeiling {d : ℝ≥0} (hd : 0 < d) (t : ℝ≥0) :
    t ≤ nativeStoppingCeiling d t := by
  rw [nativeStoppingCeiling, le_div_iff₀ hd]
  simpa only [mul_comm] using Nat.le_ceil (d * t)

theorem nativeStoppingCeiling_lt {d : ℝ≥0} (hd : 0 < d) (t : ℝ≥0) :
    nativeStoppingCeiling d t < t + d⁻¹ := by
  rw [nativeStoppingCeiling, div_lt_iff₀ hd]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ d * t from bot_le)
  calc
    _ < d * t + 1 := hceil
    _ = (t + d⁻¹) * d := by rw [add_mul, inv_mul_cancel₀ hd.ne']; ring

theorem nativeStoppingCeiling_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ => nativeStoppingCeiling ((n : ℝ≥0) + 1) t) atTop (𝓝 t) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv) (fun n => ?_) (fun n => ?_)
  · exact le_nativeStoppingCeiling (d := (n : ℝ≥0) + 1) (by positivity) t
  · exact (nativeStoppingCeiling_lt (d := (n : ℝ≥0) + 1) (by positivity) t).le

end Mesh

section StoppedFibers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0)
  (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))

/-- The actual ceiling fiber, intersected with an actual stopped-past event,
is measurable at its upper grid endpoint.  No filtration augmentation is used. -/
theorem nativeStoppingCeiling_fiber_measurable {d : ℝ≥0} (hd : 0 < d) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (j : ℕ) :
    MeasurableSet[F ((j : ℝ≥0) / d)] (A ∩ {ω | ⌈d * T ω⌉₊ = j}) := by
  have hAt (r : ℝ≥0) : MeasurableSet[F r] (A ∩ {ω | T ω ≤ r}) := by
    simpa only [WithTop.coe_le_coe] using hA.2 r
  cases j with
  |
    zero =>
    have hzero (ω : Ω) : (⌈d * T ω⌉₊ = 0) ↔ T ω ≤ 0 := by
      rw [Nat.ceil_eq_zero]
      constructor
      · intro h
        exact le_of_mul_le_mul_left (by simpa only [mul_zero] using h) hd
      · intro h
        simpa only [mul_zero] using mul_le_mul_of_nonneg_left h hd.le
    have heq : A ∩ {ω | ⌈d * T ω⌉₊ = 0} = A ∩ {ω | T ω ≤ 0} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hzero]
    have hz : MeasurableSet[F 0] (A ∩ {ω | ⌈d * T ω⌉₊ = 0}) := by
      rw [heq]
      exact hAt 0
    have hgrid : ((0 : ℕ) : ℝ≥0) / d = 0 := by norm_num
    exact
      (congrArg (fun r : ℝ≥0 => @MeasurableSet Ω (F r) (A ∩ {ω | ⌈d * T ω⌉₊ = 0})) hgrid).mpr
        hz
  | succ
    j =>
    have hs (ω : Ω) :
      (⌈d * T ω⌉₊ = j + 1) ↔ T ω ≤ ((j + 1 : ℕ) : ℝ≥0) / d ∧ ¬T ω ≤ (j : ℝ≥0) / d := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j)]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, le_div_iff₀ hd, not_le]
      simpa only [mul_comm] using
        (and_comm :
          ((j : ℝ≥0) < d * T ω ∧ d * T ω ≤ (j + 1 : ℕ)) ↔
            (d * T ω ≤ (j + 1 : ℕ) ∧ (j : ℝ≥0) < d * T ω))
    have heq :
      A ∩ {ω | ⌈d * T ω⌉₊ = j + 1} =
        (A ∩ {ω | T ω ≤ ((j + 1 : ℕ) : ℝ≥0) / d}) \ (A ∩ {ω | T ω ≤ (j : ℝ≥0) / d}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, hs]
      tauto
    rw [heq]
    exact (hAt _).diff (F.mono (by gcongr; exact Nat.le_succ j) _ (hAt _))

end StoppedFibers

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

variable {Ω G : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] (P : Measure Ω) [IsProbabilityMeasure P]
  (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → G) (ν : Measure G) [IsProbabilityMeasure ν]
  (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hLaw : ∀ t, HasLaw (X t) ν P)
  (hFresh : ∀ t, Indep (F t) ((inferInstance : MeasurableSpace G).comap (X t)) P)
  (T : Ω → ℝ≥0) (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) (H : ℝ≥0)
  (hBound : ∀ ω, T ω ≤ H)

include hXm hT hBound in
private theorem native_boundedStoppingCeiling_measurable (d : ℝ≥0) (hd : 0 < d) :
    Measurable (fun ω => X (nativeStoppingCeiling d (T ω)) ω) := by
  let J (ω : Ω) : ℕ := ⌈d * T ω⌉₊
  let N : ℕ := ⌈d * H⌉₊ + 1
  have hJ (ω : Ω) : J ω < N :=
    Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hBound ω) hd.le))
  have hCell (j : ℕ) : MeasurableSet {ω | J ω = j} := by
    have h :=
      nativeStoppingCeiling_fiber_measurable F T hT hd (A := univ) MeasurableSet.univ j
    exact F.le _ _ (by simpa only [univ_inter] using h)
  have heq :
    (fun ω => X (nativeStoppingCeiling d (T ω)) ω) = fun ω =>
      ∑ j ∈ Finset.range N, {ω | J ω = j}.indicator (X ((j : ℝ≥0) / d)) ω := by
    simpa only [univ_inter, indicator_univ, J, nativeStoppingCeiling] using
      native_indicator_selection_eq_sum univ J N hJ (fun j => X ((j : ℝ≥0) / d))
  rw [heq]
  exact Finset.measurable_sum _ fun j _ => (hXm _).indicator (hCell j)

omit [SecondCountableTopology G] [IsProbabilityMeasure ν] in
include hXm hLaw hFresh hBound in
private theorem native_boundedStoppingCeiling_setIntegral {A : Set Ω}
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

omit [IsProbabilityMeasure ν] in
include hXm hXc hLaw hFresh hBound in
/-- The genuine stopped-time factorization against every actual stopped-past
event.  It is obtained from finite ceiling fibers and Brownian-path continuity,
not supplied as a separate freshness or strong-Markov assumption. -/
theorem native_boundedStopping_setIntegral {A : Set Ω}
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
            (native_boundedStoppingCeiling_measurable F X hXm T hT H hBound _
              (by positivity))).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ => ae_of_all _ (fun _ => f.norm_coe_le_norm _)) hLimit
  have hConst :
    (fun n : ℕ => ∫ ω in A, f (X (nativeStoppingCeiling (n + 1) (T ω)) ω) ∂P) = fun _ =>
      P.real A * ∫ x, f x ∂ν := by
    funext n
    exact
      native_boundedStoppingCeiling_setIntegral P F X ν hXm hLaw hFresh T hT H hBound hA f _
        (by positivity)
  simp only [Function.comp_def] at hConv
  rw [hConst] at hConv
  exact tendsto_nhds_unique hConv tendsto_const_nhds

include hXm hXc hLaw hFresh hBound in
/-- A continuous family with one fixed law and deterministic-time freshness
is fresh with that same law at every bounded native stopping time. -/
theorem native_boundedStopping_fresh_hasLaw :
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
        (native_boundedStoppingCeiling_measurable F X hXm T hT H hBound _
            (by positivity)).aemeasurable)
      hLim
  have hWhole (f : G →ᵇ ℝ) : (∫ ω, f (X (T ω) ω) ∂P) = ∫ x, f x ∂ν := by
    simpa using
      native_boundedStopping_setIntegral P F X ν hXm hXc hLaw hFresh T hT H hBound (A := univ)
        MeasurableSet.univ f
  have hlaw : HasLaw (fun ω => X (T ω) ω) ν P := by
    refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
    rw [integral_map hm f.continuous.aestronglyMeasurable]
    exact hWhole f
  refine ⟨indep_comap_of_bcf hT.measurableSpace_le hm (fun A hA f => ?_), hlaw⟩
  rw [hWhole]
  exact native_boundedStopping_setIntegral P F X ν hXm hXc hLaw hFresh T hT H hBound hA f

end BoundedStopping

end C201.AppendixB.Path
