/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.StoppingDomainFinite
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The bounded one-sided stopping domain for a free Brownian bridge. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓟[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)
local notation "𝓤" => C(Set.Icc (0 : ℝ) 1, ℝ)
local notation "𝓦" => C(ℝ≥0, ℝ)

/-- The free suffix law conditional on the full stopped sigma-field at
any bounded stopping time strictly before the terminal time.
Source: KM-OUTLINE-INT, §2, upper dyadic stopping-domain argument in Rise. -/
theorem map_stoppingSuffix_restrict (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ)
    (τ : 𝓟[T] → ℝ≥0)
    (hτ : IsStoppingTime (bridgePathFiltration T) (fun p => (τ p : WithTop ℝ≥0)))
    (hcap : ∀ p, τ p ≤ A) (E : Set 𝓟[T]) (hE : MeasurableSet[hτ.measurableSpace] E) :
    ((brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E).map
        (fun p => movingSuffix hA (boundedStopTime τ hcap p) p) =
      stoppingSuffixKernel W hA y τ hτ hcap ∘ₘ
        (brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E := by
  let μ : Measure 𝓟[T] := brownianBridgeLaw hT x y W
  let σ : ℕ → 𝓟[T] → ℝ≥0 := fun n p => cappedDyadicCeil A n (τ p)
  have hb := cappedDyadicCeil_properties_provider A
  have hσ (n : ℕ) : IsStoppingTime (bridgePathFiltration T)
      (fun p => (σ n p : WithTop ℝ≥0)) :=
    isStoppingTime_cappedDyadicCeil_provider _ τ hτ A n
  have hσcap (n : ℕ) (p : 𝓟[T]) : σ n p ≤ A := (hb.2.1 n (τ p) (hcap p)).2
  have hfinite (n : ℕ) : (range (σ n)).Finite := by
    apply (hb.1 n).subset
    rintro _ ⟨p, rfl⟩
    exact ⟨τ p, hcap p, rfl⟩
  let κ := stoppingSuffixKernel W hA y τ hτ hcap
  let κn := fun n => stoppingSuffixKernel W hA y (σ n) (hσ n) (hσcap n)
  have hm (n : ℕ) := measurable_stoppingSuffix hA (σ n) (hσ n) (hσcap n)
  have hD := measurable_stoppingSuffix hA τ hτ hcap
  -- Every event known at the hit remains known at an upper rounding.
  have happ (n : ℕ) :
      (μ.restrict E).map (fun p => movingSuffix hA (boundedStopTime (σ n) (hσcap n) p) p) =
        κn n ∘ₘ μ.restrict E := by
    apply map_stoppingSuffix_restrict_of_finite_range W hW hT hA x y
      (σ n) (hσ n) (hσcap n) (hfinite n) E
    exact (hτ.measurableSpace_mono (hσ n) fun p =>
      WithTop.coe_le_coe.mpr (hb.2.1 n (τ p) (hcap p)).1) E hE
  have heq (n : ℕ) (p : 𝓟[T]) : boundedStopTime (σ n) (hσcap n) p =
      dyadicSuffixStart A n (boundedStopTime τ hcap p) := rfl
  have hlim (p : 𝓟[T]) :
      Tendsto (fun n => movingSuffix hA (boundedStopTime (σ n) (hσcap n) p) p)
        atTop (𝓝 (movingSuffix hA (boundedStopTime τ hcap p) p)) := by
    simp_rw [heq]
    exact tendsto_movingSuffix_dyadic hA _ p
  -- Bounded continuous tests identify the restricted finite future measures.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have htest : Tendsto
      (fun n => ∫ p, f (movingSuffix hA (boundedStopTime (σ n) (hσcap n) p) p) ∂μ.restrict E)
      atTop (𝓝 (∫ p, f (movingSuffix hA (boundedStopTime τ hcap p) p) ∂μ.restrict E)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact (f.continuous.measurable.comp (hm n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun p => f.norm_coe_le_norm _
    · exact ae_of_all _ fun p => f.continuous.continuousAt.tendsto.comp (hlim p)
  have hinnerMeas (η : Kernel 𝓟[T] 𝓤) [IsMarkovKernel η] :
      StronglyMeasurable (fun p => ∫ q, f q ∂η p) :=
    f.continuous.stronglyMeasurable.integral_kernel
  have hbound (η : Kernel 𝓟[T] 𝓤) [IsMarkovKernel η] (p : 𝓟[T]) :
      ‖∫ q, f q ∂η p‖ ≤ ‖f‖ := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (ae_of_all (η p) (fun q => f.norm_coe_le_norm q))
  have hinnerLim (p : 𝓟[T]) :
      Tendsto (fun n => ∫ q, f q ∂κn n p) atTop (𝓝 (∫ q, f q ∂κ p)) := by
    change Tendsto (fun n => ∫ q, f q ∂stoppingSuffixKernel W hA y (σ n) (hσ n) (hσcap n) p)
      atTop (𝓝 (∫ q, f q ∂stoppingSuffixKernel W hA y τ hτ hcap p))
    simp_rw [stoppingSuffixKernel_apply, heq]
    have hl := tendsto_movingSuffixLaw_dyadic W hA y (boundedStopTime τ hcap p) p
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      f).continuousAt.tendsto.comp hl
  have hkernelTest : Tendsto (fun n => ∫ p, ∫ q, f q ∂κn n p ∂μ.restrict E)
      atTop (𝓝 (∫ p, ∫ q, f q ∂κ p ∂μ.restrict E)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact (hinnerMeas (κn n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (hbound (κn n))
    · exact ae_of_all _ hinnerLim
  have hcomp (η : Kernel 𝓟[T] 𝓤) [IsMarkovKernel η] :
      (∫ q, f q ∂η ∘ₘ μ.restrict E) = ∫ p, ∫ q, f q ∂η p ∂μ.restrict E := by
    have hf := f.integrable (μ := η ∘ₘ μ.restrict E)
    rw [Measure.comp_eq_comp_const_apply] at hf ⊢
    rw [Kernel.integral_comp hf, Kernel.const_apply]
  have htests (n : ℕ) :
      (∫ p, f (movingSuffix hA (boundedStopTime (σ n) (hσcap n) p) p) ∂μ.restrict E) =
        ∫ p, ∫ q, f q ∂κn n p ∂μ.restrict E := by
    rw [← hcomp (κn n), ← happ n]
    exact (integral_map_of_stronglyMeasurable (hm n) f.continuous.stronglyMeasurable).symm
  rw [integral_map_of_stronglyMeasurable hD f.continuous.stronglyMeasurable, hcomp κ]
  apply tendsto_nhds_unique htest
  exact hkernelTest.congr fun n => (htests n).symm

/-- The one-sided stopping-domain conditioning identity holds for every
nonnegative jointly measurable test of stopped-prefix data and the
unit-parametrized suffix. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem lintegral_stoppingSuffix {S : Type*} [MeasurableSpace S]
    (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ)
    (τ : 𝓟[T] → ℝ≥0)
    (hτ : IsStoppingTime (bridgePathFiltration T) (fun p => (τ p : WithTop ℝ≥0)))
    (hcap : ∀ p, τ p ≤ A) (X : 𝓟[T] → S) (hX : Measurable[hτ.measurableSpace] X)
    (F : S × 𝓤 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (X p, movingSuffix hA (boundedStopTime τ hcap p) p)
      ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T])) =
      ∫⁻ p, ∫⁻ q, F (X p, q) ∂stoppingSuffixKernel W hA y τ hτ hcap p
        ∂(brownianBridgeLaw hT x y W : Measure 𝓟[T]) :=
  lintegral_joint_of_restrict_map_eq hτ.measurableSpace
    (brownianBridgeLaw hT x y W : Measure 𝓟[T]) hτ.measurableSpace_le
    _ (measurable_stoppingSuffix hA τ hτ hcap) _
    (map_stoppingSuffix_restrict W hW hT hA x y τ hτ hcap) X hX F hF

end PathLaws.BrownianBridgeGibbs
