/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Extension
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.ConditionalShift
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Conditioning the calibration on the original weights

The Doob–Dynkin factor is measurable in the original edge field. Additivity, domination,
covariance, integrability and the means all survive conditioning, with simultaneous countable
clauses.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

/-- The edge-measurable dominated cocycle with prescribed mean (the calibration). -/
structure IsCalibration (P : Measure Config) (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) : Prop where
  measurable : ∀ x y, Measurable (fun ω => B ω x y)
  identities : ∀ᵐ ω ∂P,
    (∀ x y z, B ω x z = B ω x y + B ω y z) ∧
    (∀ x y, |B ω x y| ≤ (passageTime ω x y : ℝ)) ∧
    ∀ u x y, B (Shape.shift u ω) x y = B ω (x + u) (y + u)
  integrable : ∀ x y, Integrable (fun ω => B ω x y) P
  mean : ∀ x y, (∫ ω, B ω x y ∂P) = h (toPlane (y - x))

theorem exists_calibration {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x) :
    ∃ B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ, IsCalibration P h B := by
  obtain ⟨ν, henv, hstat, hident, hmean⟩ := exists_stationary_calibration hPF hmin hμ h hdom
  let Q : Measure State := ν
  let C (x y : ℤ × ℤ) : State → ℝ := Q[(fun ξ => increment ξ x y) | originalSigma]
  have hC (x y : ℤ × ℤ) : StronglyMeasurable[originalSigma] (C x y) :=
    stronglyMeasurable_condExp
  choose B hB hEq using fun x y => (hC x y).exists_eq_measurable_comp
  let cal (ω : Config) (x y : ℤ × ℤ) : ℝ := B x y ω
  have hmeas x y : Measurable (fun ω => cal ω x y) := (hB x y).measurable
  have transfer {p : Config → Prop} (hp : MeasurableSet {ω | p ω})
      (ha : ∀ᵐ ξ ∂Q, p (environment ξ)) : ∀ᵐ ω ∂P, p ω := by
    rw [← henv.map_eq]
    exact (mem_ae_map_iff henv.measurable.aemeasurable hp).2 ha
  have hadd (x y z : ℤ × ℤ) :
      ∀ᵐ ω ∂P, cal ω x z = cal ω x y + cal ω y z := by
    apply transfer (measurableSet_eq_fun (hmeas x z) ((hmeas x y).fun_add (hmeas y z)))
    have ha : (fun ξ => increment ξ x z) =ᵐ[Q]
        (fun ξ => increment ξ x y) + (fun ξ => increment ξ y z) := by
      filter_upwards [hident] with ξ hξ using hξ.1 x y z
    have hc := (condExp_congr_ae (m := originalSigma) ha).trans
      (condExp_add (hmean x y).1 (hmean y z).1 originalSigma)
    filter_upwards [hc] with ξ hξ
    change C x z ξ = C x y ξ + C y z ξ at hξ
    simpa only [hEq, Function.comp_apply, cal] using hξ
  have hdomC (x y : ℤ × ℤ) :
      ∀ᵐ ξ ∂Q, |C x y ξ| ≤ (passageTime (environment ξ) x y : ℝ) := by
    have hTi : Integrable (fun ξ => (passageTime (environment ξ) x y : ℝ)) Q :=
      henv.integrable_comp_of_integrable (Shape.integrable_passageTime hPF hmin x y)
    have hTs : StronglyMeasurable[originalSigma]
        (fun ξ => (passageTime (environment ξ) x y : ℝ)) :=
      ((Shape.measurable_passageTime_real x y).comp (comap_measurable
        environment)).stronglyMeasurable
    have hCT := condExp_of_stronglyMeasurable originalSigma_le hTs hTi
    have hd : (fun ξ => |increment ξ x y|) ≤ᵐ[Q]
        (fun ξ => (passageTime (environment ξ) x y : ℝ)) := by
      filter_upwards [hident] with ξ hξ using hξ.2 x y
    have hc := condExp_mono (m := originalSigma) (hmean x y).1.abs hTi hd
    filter_upwards [abs_condExp_ae_le_condExp_abs (μ := Q) (m := originalSigma)
      (fun ξ => increment ξ x y), hc] with ξ ha hb
    rw [hCT] at hb
    exact ha.trans hb
  have hbound (x y : ℤ × ℤ) :
      ∀ᵐ ω ∂P, |cal ω x y| ≤ (passageTime ω x y : ℝ) := by
    apply transfer (measurableSet_le (continuous_abs.measurable.comp (hmeas x y))
      (Shape.measurable_passageTime_real x y))
    simpa only [hEq, Function.comp_apply, cal] using hdomC x y
  have hcov (u x y : ℤ × ℤ) :
      ∀ᵐ ω ∂P, cal (Shape.shift u ω) x y = cal ω (x + u) (y + u) := by
    apply transfer (measurableSet_eq_fun ((hmeas x y).comp (Shape.shift u).measurable)
      (hmeas (x + u) (y + u)))
    have hc := condExp_comp_equiv originalSigma originalSigma_le (shiftEquiv u) (hstat u)
      (measurable_originalSigma_shift u) (measurable_originalSigma_shift (-u)) (hmean x y).1
    have he : (fun ξ => increment ξ x y) ∘ shiftEquiv u =
        (fun ξ => increment ξ (x + u) (y + u)) := by
      funext ξ
      rfl
    rw [he] at hc
    filter_upwards [hc] with ξ hξ
    change C (x + u) (y + u) ξ = C x y (shiftState u ξ) at hξ
    simpa only [hEq, Function.comp_apply, environment_shiftState, cal] using hξ.symm
  have hint (x y : ℤ × ℤ) : Integrable (fun ω => cal ω x y) P := by
    apply (henv.integrable_comp (hmeas x y).aestronglyMeasurable).1
    rw [show (fun ω => cal ω x y) ∘ environment = C x y from (hEq x y).symm]
    exact integrable_condExp
  refine ⟨cal, hmeas, ?_, hint, ?_⟩
  · have ha := ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun z => hadd x y z
    have hd := ae_all_iff.2 fun x => ae_all_iff.2 fun y => hbound x y
    have hc := ae_all_iff.2 fun u => ae_all_iff.2 fun x => ae_all_iff.2 fun y => hcov u x y
    filter_upwards [ha, hd, hc] with ω ha hd hc
    exact ⟨ha, hd, hc⟩
  · intro x y
    calc
      _ = ∫ ξ, cal (environment ξ) x y ∂Q := by
        have hh := integral_map (μ := Q) henv.measurable.aemeasurable
          (hmeas x y).aestronglyMeasurable
        rw [henv.map_eq] at hh
        exact hh
      _ = ∫ ξ, C x y ξ ∂Q := by rw [hEq x y]; rfl
      _ = ∫ ξ, increment ξ x y ∂Q := integral_condExp originalSigma_le
      _ = _ := (hmean x y).2

end AhlbergHoffman.Strict.Calibration
