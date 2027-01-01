/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntReturnPin
import LeanPool.FPPFluctuations.Lattice.IntCaps.Finishing
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom
import LeanPool.FPPFluctuations.Lattice.IntStripWindow.Finishing
import LeanPool.FPPFluctuations.Lattice.IntReturnLower.Finishing

/-! Unconditional exports for INT-RETURN-PIN. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_return_pin_profile
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (γ v σ C r₀ : ℝ) (hγ : |γ| ≤ 1) (hσ : |σ| = 1) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hmean : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      let y := x + v + σ * r
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧
      (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam →
    ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ →
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
      let h : ℚ := 1 + 2 * τ
      let v₀ := v + 4 * σ * r
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)} := by
  exact int_return_pin_profile_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_free_connect (fun F _ P _ => int_tendsto_translated_strip_law F P)
    @int_strip_compare_on_window @int_return_pin_lower_tail F hexp hatom P hP μ hμ n t hn ht hq K hK
    hcmp L Ldisc hmap hlim γ v σ C r₀ hγ hσ hC hr₀ hsupport hmean

end FPPLattice
