/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.CenteredBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Brownian bridge disintegration

Brownian endpoint disintegration and finite-grid bridge densities used in [BI-4.3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws
open BridgeDisintegrationAux

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓒[" T "]" =>
  C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)

variable (W : ProbabilityMeasure 𝓦)

/-- Signed Brownian endpoint disintegration, with conditional and
outer integrability conclusions; the integrable version of the
endpoint formula used in [BI-4.3]. -/
theorem integral_brownian_endpoint_disintegration_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ)
    (F : 𝓒[T] → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun w => F (brownianSegment T x w))
      (scaledPathLaw v W : Measure 𝓦)) :
    (∀ᵐ y ∂gaussianReal x (v * T),
      Integrable F
        (brownianBridgeLaw hT x y
          (scaledPathLaw v W) : Measure 𝓒[T])) ∧
    Integrable (fun y : ℝ =>
      gaussianPDFReal x (v * T) y *
        (∫ X, F X
          ∂(brownianBridgeLaw hT x y
            (scaledPathLaw v W) : Measure 𝓒[T]))) volume ∧
    (∫ w, F (brownianSegment T x w)
      ∂(scaledPathLaw v W : Measure 𝓦)) =
    ∫ y : ℝ, gaussianPDFReal x (v * T) y *
      (∫ X, F X
        ∂(brownianBridgeLaw hT x y
          (scaledPathLaw v W) : Measure 𝓒[T])) := by
  have mB := measurable_bridge_joint hT x
  have hvT : v * T ≠ 0 := mul_ne_zero hv.ne' (NNReal.coe_pos.mp hT).ne'
  let μ := (scaledPathLaw v W : Measure 𝓦)
  let G := fun p : ℝ × 𝓦 => F (brownianBridgePath hT x p.1 p.2)
  -- Transfer absolute integrability to the independent product representation.
  have hMap : Integrable F (μ.map (brownianSegment T x)) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_segment T x).aemeasurable).2 hFi
  rw [map_segment_eq_bridge_product W hW v T hT x] at hMap
  have hG : Integrable G ((gaussianReal x (v * T)).prod μ) :=
    (integrable_map_measure hF.aestronglyMeasurable mB.aemeasurable).1 hMap
  have hInner (y : ℝ) :
      (∫ w, G (y, w) ∂μ) =
        ∫ X, F X ∂(brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T]) := by
    exact (integral_map (measurable_brownianBridgePath hT x y).aemeasurable
      hF.aestronglyMeasurable).symm
  have hOuter := hG.integral_prod_left
  simp_rw [hInner] at hOuter
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hG.prod_right_ae] with y hy
    exact (integrable_map_measure hF.aestronglyMeasurable
      (measurable_brownianBridgePath hT x y).aemeasurable).2 hy
  · -- The Gaussian density converts outer integrability to a Lebesgue statement.
    rw [gaussianReal_of_var_ne_zero _ hvT] at hOuter
    have h := (integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).1 hOuter
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm]
      using h
  · calc
      _ = ∫ X, F X ∂(μ.map (brownianSegment T x)) :=
        (integral_map (measurable_segment T x).aemeasurable hF.aestronglyMeasurable).symm
      _ = ∫ p, G p ∂(gaussianReal x (v * T)).prod μ := by
        rw [map_segment_eq_bridge_product W hW v T hT x,
          integral_map mB.aemeasurable hF.aestronglyMeasurable]
      _ = ∫ y, ∫ w, G (y, w) ∂μ ∂gaussianReal x (v * T) := integral_prod G hG
      _ = _ := by
        simp_rw [hInner]
        exact integral_gaussianReal_eq_integral_smul hvT

private theorem bridge_scaled_map (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ) :
    (brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T]) =
      (W : Measure 𝓦).map (fun w => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)) := by
  change ((W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w)).map _ = _
  exact Measure.map_map (measurable_brownianBridgePath hT x y) (by fun_prop)

private theorem measurable_reverseIntervalPath (s t : ℝ) :
    Measurable (reverseIntervalPath s t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

/-- Reversing a Brownian bridge exchanges its endpoints, as used
for the second-half occupation estimate in [BI-4.3]. -/
theorem map_reverseIntervalPath_brownianBridgeLaw_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ) :
    (brownianBridgeLaw hT x y
      (scaledPathLaw v W) : Measure 𝓒[T]).map
        (reverseIntervalPath 0 (T : ℝ)) =
    (brownianBridgeLaw hT y x
      (scaledPathLaw v W) : Measure 𝓒[T]) := by
  classical
  rw [bridge_scaled_map W v T hT x y, bridge_scaled_map W v T hT y x]
  have mR := measurable_reverseIntervalPath 0 (T : ℝ)
  have mX : Measurable (fun w : 𝓦 => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)) :=
    (measurable_brownianBridgePath hT x y).comp (by fun_prop)
  have mY : Measurable (fun w : 𝓦 => brownianBridgePath hT y x (Real.sqrt (v : ℝ) • w)) :=
    (measurable_brownianBridgePath hT y x).comp (by fun_prop)
  rw [Measure.map_map mR mX]
  -- Reversal preserves the bridge covariance and exchanges its affine mean endpoints.
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ))) dense_univ
  intro F
  let τ (i : F) : Set.Icc (0 : ℝ) (T : ℝ) := i.val.val
  let ρ (i : F) : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨(T : ℝ) - (τ i).val, by constructor <;> linarith [(τ i).property.1, (τ i).property.2]⟩
  have mE : Measurable (fun X : 𝓒[T] => fun i : F => X (τ i)) :=
    .of_eval fun i => ContinuousMap.measurable_eval (τ i)
  rw [Measure.map_map mE (mR.comp mX), Measure.map_map mE mY]
  have hX := BridgeDisintegrationAux.bridge_scaled_eval hT x y (Real.sqrt (v : ℝ))
    (W : Measure 𝓦) hW.toIsPreBrownianReal ρ
  have hY := BridgeDisintegrationAux.bridge_scaled_eval hT y x (Real.sqrt (v : ℝ))
    (W : Measure 𝓦) hW.toIsPreBrownianReal τ
  simp only [Function.comp_def, reverseIntervalPath, ContinuousMap.coe_mk, zero_add]
  change (W : Measure 𝓦).map (fun w i => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w) (ρ i)) =
    (W : Measure 𝓦).map (fun w i => brownianBridgePath hT y x (Real.sqrt (v : ℝ) • w) (τ i))
  apply BridgeDisintegrationAux.gaussian_map_eq_of_mean_covariance hX.1 hY.1
  · intro i
    rw [hX.2.1, hY.2.1]
    change x + (((T : ℝ) - (τ i).val) - 0) / ((T : ℝ) - 0) * (y - x) =
      y + ((τ i).val - 0) / ((T : ℝ) - 0) * (x - y)
    field_simp [sub_zero, ne_of_gt hT]
    ring
  · intro i j
    rw [hX.2.2, hY.2.2]
    congr 1
    change min (((T : ℝ) - (τ i).val) - 0) (((T : ℝ) - (τ j).val) - 0) -
      (((T : ℝ) - (τ i).val) - 0) * (((T : ℝ) - (τ j).val) - 0) / ((T : ℝ) - 0) =
      min ((τ i).val - 0) ((τ j).val - 0) - ((τ i).val - 0) * ((τ j).val - 0) / ((T : ℝ) - 0)
    simp only [sub_zero]
    rcases le_total (τ i).val (τ j).val with hij | hji
    · rw [min_eq_left hij, min_eq_right (sub_le_sub_left hij _)]
      field_simp [ne_of_gt hT]
      ring
    · rw [min_eq_right hji, min_eq_left (sub_le_sub_left hji _)]
      field_simp [ne_of_gt hT]
      ring

/-- The difference of independent bridges is a bridge with the
difference endpoints and the sum of their variance rates.
This identifies the variance-two centered bridge in [BI-4.3]. -/
theorem map_sub_brownianBridgeLaw_prod_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v₁ v₂ T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ))
    (x₁ y₁ x₂ y₂ : ℝ) :
    ((brownianBridgeLaw hT x₁ y₁
        (scaledPathLaw v₁ W) : Measure 𝓒[T]).prod
      (brownianBridgeLaw hT x₂ y₂
        (scaledPathLaw v₂ W) : Measure 𝓒[T])).map
          (fun X : 𝓒[T] × 𝓒[T] => X.2 - X.1) =
    (brownianBridgeLaw hT (x₂ - x₁) (y₂ - y₁)
      (scaledPathLaw (v₁ + v₂) W) : Measure 𝓒[T]) := by
  classical
  let X := fun w : 𝓦 => brownianBridgePath hT x₁ y₁ (Real.sqrt (v₁ : ℝ) • w)
  let Y := fun w : 𝓦 => brownianBridgePath hT x₂ y₂ (Real.sqrt (v₂ : ℝ) • w)
  let Z := fun w : 𝓦 => brownianBridgePath hT (x₂ - x₁) (y₂ - y₁)
    (Real.sqrt ((v₁ + v₂ : ℝ≥0) : ℝ) • w)
  have mX : Measurable X := (measurable_brownianBridgePath hT x₁ y₁).comp (by fun_prop)
  have mY : Measurable Y := (measurable_brownianBridgePath hT x₂ y₂).comp (by fun_prop)
  have mZ : Measurable Z := (measurable_brownianBridgePath hT (x₂ - x₁) (y₂ - y₁)).comp (by
    fun_prop)
  have mD : Measurable (fun p : 𝓒[T] × 𝓒[T] => p.2 - p.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((ContinuousMap.measurable_eval u).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval u).comp measurable_fst)
  rw [bridge_scaled_map W v₁ T hT x₁ y₁, bridge_scaled_map W v₂ T hT x₂ y₂,
    bridge_scaled_map W (v₁ + v₂) T hT (x₂ - x₁) (y₂ - y₁)]
  rw [Measure.map_prod_map _ _ mX mY, Measure.map_map mD (mX.prodMap mY)]
  -- Independent Gaussian differences subtract the affine means and add covariances.
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ))) dense_univ
  intro F
  let τ (i : F) : Set.Icc (0 : ℝ) (T : ℝ) := i.val.val
  have mE : Measurable (fun X : 𝓒[T] => fun i : F => X (τ i)) :=
    .of_eval fun i => ContinuousMap.measurable_eval (τ i)
  rw [Measure.map_map mE (mD.comp (mX.prodMap mY)), Measure.map_map mE mZ]
  have hX := BridgeDisintegrationAux.bridge_scaled_eval hT x₁ y₁ (Real.sqrt (v₁ : ℝ))
    (W : Measure 𝓦) hW.toIsPreBrownianReal τ
  have hY := BridgeDisintegrationAux.bridge_scaled_eval hT x₂ y₂ (Real.sqrt (v₂ : ℝ))
    (W : Measure 𝓦) hW.toIsPreBrownianReal τ
  have hZ := BridgeDisintegrationAux.bridge_scaled_eval hT (x₂ - x₁) (y₂ - y₁)
    (Real.sqrt ((v₁ + v₂ : ℝ≥0) : ℝ)) (W : Measure 𝓦) hW.toIsPreBrownianReal τ
  have hD := BridgeDisintegrationAux.gaussian_difference_prod hX.1 hY.1
  change ((W : Measure 𝓦).prod (W : Measure 𝓦)).map
    (fun p i => Y p.2 (τ i) - X p.1 (τ i)) = (W : Measure 𝓦).map (fun w i => Z w (τ i))
  apply BridgeDisintegrationAux.gaussian_map_eq_of_mean_covariance hD.1 hZ.1
  · intro i
    simp only [Pi.sub_apply]
    rw [hD.2.1, hX.2.1, hY.2.1, hZ.2.1]
    ring
  · intro i j
    simp only [Pi.sub_apply]
    rw [hD.2.2, hX.2.2, hY.2.2, hZ.2.2, Real.sq_sqrt v₁.coe_nonneg,
      Real.sq_sqrt v₂.coe_nonneg, Real.sq_sqrt (v₁ + v₂).coe_nonneg, NNReal.coe_add]
    ring

private theorem measurable_prefix {T a : ℝ≥0} (ha : a ≤ T) : Measurable (prefixPath ha) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

-- [BI-4.3]: test endpoint disintegration on a finite grid and an endpoint event.
private theorem lintegral_bridge_grid_disintegration_set {ι : Type*} [Finite ι]
    (W : ProbabilityMeasure 𝓦) (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) (x : ℝ)
    (u : ι → Set.Icc (0 : ℝ) (T : ℝ)) (Ψ : (ι → ℝ) → ℝ≥0∞) (mΨ : Measurable Ψ)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ z in s, ENNReal.ofReal (gaussianPDFReal x (v * T) z) *
      (∫⁻ w, Ψ (fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (u i))
        ∂(W : Measure 𝓦))) =
    ∫⁻ w, s.indicator (fun _ => Ψ (fun i => x + Real.sqrt (v : ℝ) * w ⟨(u i).val,
        (u i).property.1⟩))
      (x + Real.sqrt (v : ℝ) * w T) ∂(W : Measure 𝓦) := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  let U := (fun X : 𝓒[T] => X ⟨(T : ℝ), T.coe_nonneg, le_rfl⟩) ⁻¹' s |>.indicator
    (fun X => Ψ (fun i => X (u i)))
  have mU : Measurable U := (mΨ.comp (.of_eval fun _ => ContinuousMap.measurable_eval _)).indicator
    ((ContinuousMap.measurable_eval _) hs)
  have hd := lintegral_brownian_endpoint_disintegration_provider W hW v T hv hT x U mU
  have hInner (z : ℝ) :
      (∫⁻ X, U X ∂(brownianBridgeLaw hT x z (scaledPathLaw v W) : Measure 𝓒[T])) =
        if z ∈ s then (∫⁻ w, Ψ (fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (u i))
          ∂(W : Measure 𝓦)) else 0 := by
    change (∫⁻ X, U X ∂(((W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w)).map
      (brownianBridgePath hT x z))) = _
    rw [lintegral_map mU (measurable_brownianBridgePath hT x z),
      lintegral_map (show Measurable (fun w => U (brownianBridgePath hT x z w)) from
        mU.comp (measurable_brownianBridgePath hT x z)) (by fun_prop)]
    change (∫⁻ w, if brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w)
      ⟨(T : ℝ), T.coe_nonneg, le_rfl⟩ ∈ s then
        Ψ (fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (u i)) else 0 ∂(W : Measure
          𝓦)) = _
    simp only [brownianBridgePath_end]
    split_ifs <;> simp
  calc
    _ = ∫⁻ z, ENNReal.ofReal (gaussianPDFReal x (v * T) z) *
        (∫⁻ X, U X ∂(brownianBridgeLaw hT x z (scaledPathLaw v W) : Measure 𝓒[T])) := by
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro z
      rw [hInner]
      by_cases hz : z ∈ s
      · simp only [Set.indicator_of_mem hz, ite_eq_left hz]
      · simp only [Set.indicator_of_notMem hz, ite_eq_right hz, mul_zero]
    _ = ∫⁻ w, U (brownianSegment T x w) ∂(scaledPathLaw v W : Measure 𝓦) := hd.symm
    _ = _ := by
      have mS : Measurable (brownianSegment T x) := ContinuousMap.measurable_iff_eval.mpr
        (fun q => measurable_const.add (ContinuousMap.measurable_eval (⟨q.val,
            q.property.1⟩ : ℝ≥0)))
      change (∫⁻ w, U (brownianSegment T x w) ∂(W : Measure 𝓦).map
        (fun w => Real.sqrt (v : ℝ) • w)) = _
      rw [lintegral_map (show Measurable (fun w => U (brownianSegment T x w)) from mU.comp mS) (by
        fun_prop)]
      rfl

-- [BI-4.3]: multiply the finite-grid transition product by the last transition.
private theorem lintegral_bridge_grid_endpoint_set {ι : Type*} [Finite ι]
    (W : ProbabilityMeasure 𝓦) (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T a : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T)
    (x : ℝ) (τ : ι → Set.Icc (0 : ℝ) (a : ℝ)) (φ : BoundedContinuousFunction (ι → ℝ) ℝ≥0)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ z in s, ∫⁻ w, ENNReal.ofReal (gaussianPDFReal x (v * T) z *
      (φ (fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w)
        ⟨(τ i).val, (τ i).property.1, (τ i).property.2.trans ha.le⟩) : ℝ)) ∂(W : Measure 𝓦)) =
    ∫⁻ z in s, ∫⁻ w, ENNReal.ofReal (gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a)
      (v * (T - a)) z * (φ (fun i => x + Real.sqrt (v : ℝ) * w ⟨(τ i).val, (τ i).property.1⟩) : ℝ))
      ∂(W : Measure 𝓦) := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  let σ := fun i => (⟨(τ i).val, (τ i).property.1⟩ : ℝ≥0)
  let ρ := fun i => (⟨(τ i).val, (τ i).property.1,
      (τ i).property.2.trans ha.le⟩ : Set.Icc (0 : ℝ) (T : ℝ))
  let A := fun z (w : 𝓦) => fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (ρ i)
  let E := fun w : 𝓦 => fun i => x + Real.sqrt (v : ℝ) * w (σ i)
  let f := fun z (w : 𝓦) => gaussianPDFReal x (v * T) z * (φ (A z w) : ℝ)
  let g := fun z (w : 𝓦) => gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a) (v * (T - a)) z * (φ (E w)
    : ℝ)
  change (∫⁻ z in s, ∫⁻ w, ENNReal.ofReal (f z w) ∂(W : Measure 𝓦)) =
    ∫⁻ z in s, ∫⁻ w, ENNReal.ofReal (g z w) ∂(W : Measure 𝓦)
  obtain ⟨n, t, ht, ht0, hta, r,
      hr⟩ := exists_finite_grid_refinement a σ (fun i => (τ i).property.2)
  let pick := fun b : Fin (n + 1) → ℝ => fun i : ι => b (r i)
  have cpick : Continuous pick := continuous_pi fun _ => continuous_apply _
  let H := (Prod.snd ⁻¹' s).indicator
    (fun p : (Fin (n + 1) → ℝ) × ℝ => (φ (pick p.1) : ℝ≥0∞))
  have mH : Measurable H := by
    apply Measurable.indicator _ (measurable_snd hs)
    exact (φ.continuous.measurable.comp (cpick.measurable.comp measurable_fst)).coe_nnreal_ennreal
  have hPickBridge (z : ℝ) (w : 𝓦) : pick (fun j =>
      brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w)
        ⟨(t j : ℝ), (t j).coe_nonneg, show (t j : ℝ) ≤ T from
          (hta ▸ ht.monotone (Fin.le_last j)).trans ha.le⟩) = A z w := by
    funext i
    apply congrArg (brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w))
    apply Subtype.ext
    exact congrArg (fun q : ℝ≥0 => (q : ℝ)) (hr i)
  have hPickBM (w : 𝓦) : pick (fun j => x + Real.sqrt (v : ℝ) * w (t j)) = E w := by
    funext i
    dsimp [pick, E]
    rw [hr]
  have heq : (∫⁻ z in s, ∫⁻ w, ENNReal.ofReal (f z w) ∂(W : Measure 𝓦)) =
      ∫⁻ w, H ((fun j => x + Real.sqrt (v : ℝ) * w (t j)), x + Real.sqrt (v : ℝ) * w T)
        ∂(W : Measure 𝓦) := by
    let u := fun j : Fin (n + 1) => (⟨(t j : ℝ), (t j).coe_nonneg,
      show (t j : ℝ) ≤ T from (hta ▸ ht.monotone (Fin.le_last j)).trans ha.le⟩ : Set.Icc (0 : ℝ) (T
        : ℝ))
    let Ψ := fun b : Fin (n + 1) → ℝ => (φ (pick b) : ℝ≥0∞)
    have mΨ : Measurable Ψ := (φ.continuous.measurable.comp cpick.measurable).coe_nnreal_ennreal
    calc
      _ = ∫⁻ z in s, ENNReal.ofReal (gaussianPDFReal x (v * T) z) *
          (∫⁻ w, Ψ (fun j => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (u j))
            ∂(W : Measure 𝓦)) := by
        apply setLIntegral_congr_fun hs
        intro z _
        simp only [Ψ, u, hPickBridge, f,
          ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ENNReal.ofReal_coe_nnreal]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := lintegral_bridge_grid_disintegration_set W hW v T hv hT x u Ψ mΨ s hs
  have hm := finite_grid_terminal_transition W hW v T a hv ha x n t ht ht0 hta H mH
  refine heq.trans (hm.trans ?_)
  have mB : Measurable (fun w : 𝓦 => fun j : Fin (n + 1) => x + Real.sqrt (v : ℝ) * w (t j)) :=
    .of_eval fun _ => measurable_const.add ((ContinuousMap.measurable_eval _).const_mul _)
  have cK : Continuous (fun p : 𝓦 × ℝ =>
      gaussianPDFReal (x + Real.sqrt (v : ℝ) * p.1 a) (v * (T - a)) p.2) := by
    unfold gaussianPDFReal
    fun_prop
  have mK : Measurable (fun p : 𝓦 × ℝ =>
      ENNReal.ofReal (gaussianPDFReal (x + Real.sqrt (v : ℝ) * p.1 a) (v * (T - a)) p.2) *
        H ((fun j => x + Real.sqrt (v : ℝ) * p.1 (t j)), p.2)) :=
    cK.measurable.ennreal_ofReal.mul (mH.comp ((mB.comp measurable_fst).prodMk measurable_snd))
  refine (lintegral_lintegral_swap (μ := (W : Measure 𝓦)) (ν := (volume : Measure ℝ))
    (f := fun w z => ENNReal.ofReal (gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a) (v * (T - a)) z)
      *
      H ((fun j => x + Real.sqrt (v : ℝ) * w (t j)), z)) mK.aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_indicator hs
    (fun z => ∫⁻ w, ENNReal.ofReal (g z w) ∂(W : Measure 𝓦)))
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ s
  · simp only [H, Set.indicator_of_mem (show z ∈ s from hz), Set.mem_preimage,
      Set.indicator_apply, hz, ite_true, hPickBM, g,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ENNReal.ofReal_coe_nnreal]
  · simp only [H, Set.indicator_of_notMem hz, Set.indicator_apply, Set.mem_preimage,
      hz, ite_false, mul_zero, lintegral_zero]

-- [BI-4.3]: remove the endpoint null set and divide by the terminal density.
private theorem lintegral_bridge_finite_eval_prefix {ι : Type*} [Finite ι]
    (W : ProbabilityMeasure 𝓦) (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T a : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T)
    (x y : ℝ) (τ : ι → Set.Icc (0 : ℝ) (a : ℝ)) (φ : BoundedContinuousFunction (ι → ℝ) ℝ≥0) :
    (∫⁻ w, (φ (fun i => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)
        ⟨(τ i).val, (τ i).property.1, (τ i).property.2.trans ha.le⟩) : ℝ≥0∞) ∂(W : Measure 𝓦)) =
    ∫⁻ w, ENNReal.ofReal (gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a) (v * (T - a)) y /
      gaussianPDFReal x (v * T) y) *
      (φ (fun i => x + Real.sqrt (v : ℝ) * w ⟨(τ i).val,
          (τ i).property.1⟩) : ℝ≥0∞) ∂(W : Measure 𝓦) := by
  classical
  let σ := fun i => (⟨(τ i).val, (τ i).property.1⟩ : ℝ≥0)
  let ρ := fun i => (⟨(τ i).val, (τ i).property.1,
      (τ i).property.2.trans ha.le⟩ : Set.Icc (0 : ℝ) (T : ℝ))
  let A := fun z (w : 𝓦) => fun i => brownianBridgePath hT x z (Real.sqrt (v : ℝ) • w) (ρ i)
  let E := fun w : 𝓦 => fun i => x + Real.sqrt (v : ℝ) * w (σ i)
  let f := fun z (w : 𝓦) => gaussianPDFReal x (v * T) z * (φ (A z w) : ℝ)
  let g := fun z (w : 𝓦) => gaussianPDFReal (x + Real.sqrt (v : ℝ) * w a) (v * (T - a)) z * (φ (E w)
    : ℝ)
  have cA : Continuous (Function.uncurry A) := by
    apply continuous_pi
    intro i
    change Continuous (fun p : ℝ × 𝓦 =>
      Real.sqrt (v : ℝ) * p.2 ⟨(ρ i).val - 0, _⟩ -
        ((ρ i).val - 0) / ((T : ℝ) - 0) * (Real.sqrt (v : ℝ) * p.2 ⟨(T : ℝ) - 0, _⟩) +
        x + ((ρ i).val - 0) / ((T : ℝ) - 0) * (p.1 - x))
    fun_prop
  have cE : Continuous E := by
    apply continuous_pi
    intro i
    change Continuous (fun w : 𝓦 => x + Real.sqrt (v : ℝ) * w (σ i))
    fun_prop
  have cφA : Continuous (fun p : ℝ × 𝓦 => (φ (A p.1 p.2) : ℝ)) :=
    NNReal.continuous_coe.comp (φ.continuous.comp cA)
  have cφE : Continuous (fun w : 𝓦 => (φ (E w) : ℝ)) :=
    NNReal.continuous_coe.comp (φ.continuous.comp cE)
  have cf : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    unfold gaussianPDFReal
    fun_prop
  have cg : Continuous (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    unfold gaussianPDFReal
    fun_prop
  let C : ℝ := (nnDist φ 0 : ℝ≥0)
  have hφ (z : ι → ℝ) : (φ z : ℝ) ≤ C :=
    NNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound φ z)
  have hfn : ∀ z w, 0 ≤ f z w := fun z w => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (φ
    _).coe_nonneg
  have hgn : ∀ z w, 0 ≤ g z w := fun z w => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (φ
    _).coe_nonneg
  have hfb : ∀ z w, ‖f z w‖ ≤ (Real.sqrt (2 * Real.pi * (v * T : ℝ≥0)))⁻¹ * C :=
    fun z w => gaussianPDFReal_mul_nnreal_norm_le _ _ _ _ _ (hφ _)
  have hgb : ∀ z w, ‖g z w‖ ≤ (Real.sqrt (2 * Real.pi * (v * (T - a) : ℝ≥0)))⁻¹ * C :=
    fun z w => gaussianPDFReal_mul_nnreal_norm_le _ _ _ _ _ (hφ _)
  have hSections : ∀ z, (∫⁻ w, ENNReal.ofReal (f z w) ∂(W : Measure 𝓦)) =
      ∫⁻ w, ENNReal.ofReal (g z w) ∂(W : Measure 𝓦) := by
    apply lintegral_sections_eq_everywhere (W : Measure 𝓦) f g cf.measurable cg.measurable
      (fun w => cf.comp (continuous_id.prodMk continuous_const))
      (fun w => cg.comp (continuous_id.prodMk continuous_const)) _ _ hfb hgb hfn hgn
    intro s hs _
    exact lintegral_bridge_grid_endpoint_set W hW v T a hv hT ha x τ φ s hs
  have hp : 0 < gaussianPDFReal x (v * T) y := gaussianPDFReal_pos x (v * T) y
    (mul_ne_zero hv.ne' (NNReal.coe_pos.mp hT).ne')
  have hp0 : ENNReal.ofReal (gaussianPDFReal x (v * T) y) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hRaw := hSections y
  simp only [f, g, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ENNReal.ofReal_coe_nnreal] at hRaw
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hRaw
  calc
    _ = (ENNReal.ofReal (gaussianPDFReal x (v * T) y))⁻¹ *
        (ENNReal.ofReal (gaussianPDFReal x (v * T) y) *
          ∫⁻ w, (φ (A y w) : ℝ≥0∞) ∂(W : Measure 𝓦)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by
      rw [hRaw, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hp0)]
      apply lintegral_congr
      intro w
      rw [ENNReal.ofReal_div_of_pos hp]
      simp only [div_eq_mul_inv]
      ac_rfl

/-- Before the terminal time, the bridge law has the usual
transition-density ratio relative to Brownian motion from its
initial endpoint; this gives the density in [BI-4.3]. -/
theorem map_prefixPath_brownianBridgeLaw_eq_withDensity_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T a : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T) (x y : ℝ) :
    (brownianBridgeLaw hT x y
      (scaledPathLaw v W) : Measure 𝓒[T]).map
        (prefixPath ha.le) =
    ((scaledPathLaw v W : Measure 𝓦).map
      (brownianSegment a x)).withDensity
        (fun X => ENNReal.ofReal
          (gaussianPDFReal
              (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩)
              (v * (T - a)) y /
            gaussianPDFReal x (v * T) y)) := by
  let P := (scaledPathLaw v W : Measure 𝓦).map (brownianSegment a x)
  let weight := fun X : 𝓒[a] => ENNReal.ofReal
    (gaussianPDFReal (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) (v * (T - a)) y /
      gaussianPDFReal x (v * T) y)
  have mw : Measurable weight := measurable_endpoint_ratio a (v * (T - a)) (v * T) x y
  have mP : Measurable (brownianSegment a x) := ContinuousMap.measurable_iff_eval.mpr
    (fun q => measurable_const.add (ContinuousMap.measurable_eval (⟨q.val, q.property.1⟩ : ℝ≥0)))
  have mp : Measurable (prefixPath ha.le) := ContinuousMap.measurable_iff_eval.mpr
    (fun _ => ContinuousMap.measurable_eval _)
  have hBound (X : 𝓒[a]) : weight X ≤ ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi * (v * (T - a) : ℝ≥0)))⁻¹ / gaussianPDFReal x (v * T) y) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (gaussianPDFReal_le_normalizer _ _ _)
      (gaussianPDFReal_nonneg _ _ _))
  have : IsFiniteMeasure (P.withDensity weight) := isFiniteMeasure_withDensity (ne_of_lt (calc
    (∫⁻ X, weight X ∂P) ≤ ∫⁻ _ : 𝓒[a], ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi * (v * (T - a) : ℝ≥0)))⁻¹ / gaussianPDFReal x (v * T) y) ∂P :=
      lintegral_mono hBound
    _ < ∞ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top
      _ _)))
  change (brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T]).map (prefixPath ha.le)
    = P.withDensity weight
  -- Finite evaluation events generate the interval path sigma-algebra in [BI-4.3].
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Set.Icc (0 : ℝ) (a : ℝ))) dense_univ
  intro F
  apply MeasureTheory.ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro φ
  let τ := fun i : F => i.val.val
  have mE : Measurable (fun X : 𝓒[a] => fun i : F => X (τ i)) :=
    .of_eval fun _ => ContinuousMap.measurable_eval _
  have mφ : Measurable (fun z : F → ℝ => (φ z : ℝ≥0∞)) := φ.measurable_coe_ennreal_comp
  have mφE : Measurable (fun X : 𝓒[a] => (φ (fun i => X (τ i)) : ℝ≥0∞)) := mφ.comp mE
  have mB : Measurable (fun w : 𝓦 => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)) :=
    (measurable_brownianBridgePath hT x y).comp (by fun_prop)
  have hB : (brownianBridgeLaw hT x y (scaledPathLaw v W) : Measure 𝓒[T]) =
      (W : Measure 𝓦).map (fun w => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)) := by
    change (((W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w)).map (brownianBridgePath hT x y))
      = _
    exact Measure.map_map (measurable_brownianBridgePath hT x y) (by fun_prop)
  rw [hB, Measure.map_map mp mB, Measure.map_map mE (mp.comp mB),
    lintegral_map mφ (mE.comp (mp.comp mB))]
  have hprefix := lintegral_bridge_finite_eval_prefix W hW v T a hv hT ha x y τ φ
  change (∫⁻ w, (φ (fun i => brownianBridgePath hT x y (Real.sqrt (v : ℝ) • w)
    ⟨(τ i).val, (τ i).property.1, (τ i).property.2.trans ha.le⟩) : ℝ≥0∞) ∂(W : Measure 𝓦)) = _
  refine hprefix.trans ?_
  symm
  rw [lintegral_map mφ mE, lintegral_withDensity_eq_lintegral_mul _ mw mφE]
  change (∫⁻ X, weight X * (φ (fun i => X (τ i)) : ℝ≥0∞)
    ∂(scaledPathLaw v W : Measure 𝓦).map (brownianSegment a x)) = _
  rw [lintegral_map (show Measurable (fun X => weight X * (φ (fun i => X (τ i)) : ℝ≥0∞)) from
    mw.mul mφE) mP]
  change (∫⁻ w, weight (brownianSegment a x w) * (φ (fun i => brownianSegment a x w (τ i)) : ℝ≥0∞)
    ∂(W : Measure 𝓦).map (fun w => Real.sqrt (v : ℝ) • w)) = _
  rw [lintegral_map (show Measurable (fun w => weight (brownianSegment a x w) *
      (φ (fun i => brownianSegment a x w (τ i)) : ℝ≥0∞)) from (mw.mul mφE).comp mP) (by fun_prop)]
  rfl

/-- A centered bridge restricted to `[0,a]` is dominated by
Brownian motion with factor `sqrt(T/(T-a))`. At `a=T/2` this is
the exact `sqrt 2` bound used in [BI-4.3]. -/
theorem lintegral_prefix_brownianBridgeLaw_le_provider
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    (v T a : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T)
    (F : 𝓒[a] → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (prefixPath ha.le X)
      ∂(brownianBridgeLaw hT 0 0
        (scaledPathLaw v W) : Measure 𝓒[T])) ≤
    ENNReal.ofReal
      (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) *
      (∫⁻ w, F (brownianSegment a 0 w)
        ∂(scaledPathLaw v W : Measure 𝓦)) := by
  have mw : Measurable (fun X : 𝓒[a] => ENNReal.ofReal
      (gaussianPDFReal (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) (v * (T - a)) 0 /
        gaussianPDFReal 0 (v * T) 0)) := measurable_endpoint_ratio a (v * (T - a)) (v * T) 0 0
  -- The final transition ratio is at most the ratio of the Gaussian normalizers.
  rw [← lintegral_map hF (measurable_prefix ha.le),
    map_prefixPath_brownianBridgeLaw_eq_withDensity_provider W hW v T a hv hT ha 0 0,
    lintegral_withDensity_eq_lintegral_mul _ mw hF]
  calc
    _ ≤ ∫⁻ X : 𝓒[a], ENNReal.ofReal
        (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) * F X
        ∂((scaledPathLaw v W : Measure 𝓦).map (brownianSegment a 0)) := by
      apply lintegral_mono
      intro X
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (gaussianPDFReal_centered_ratio_le v T a hv ha
          (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩))) _
    _ = _ := by
      rw [lintegral_const_mul'' _ hF.aemeasurable,
        lintegral_map hF (measurable_segment a 0)]

end PathLaws
end
