/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PowerControl
public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryFromLift

/-!
# Polynomial cost of the simultaneous form

The denominator and analytic accuracy of the output form are bounded by
a fixed power of a common input bound for the bracket coefficients, the
horizontal error and the reciprocal edge density.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Paths Chowla

namespace PowerControl

variable {β : Type*} {T D K R d ρ : β → ℝ}

theorem side (hd : PowerControl T (fun x => (d x)⁻¹))
    (h : ∀ x, 2 ≤ T x → 0 < d x ∧ d x ≤ 1) :
    PowerControl T (fun x => (CentralLift.sideSize (d x) ^ 2)⁻¹) := by
  obtain ⟨a, ha, he⟩ := ((bound_side 1 1 arithmeticConst_pos).div
    (by norm_num : (0 : ℝ) < 2)).pow 2
  refine ((const T (inv_nonneg.mpr ha.le)).mul (hd.pow (7 * 2))).down ?_
  intro x hx
  obtain ⟨h₁, h₂⟩ := h x hx
  have hb := he (d x) (d x) ⟨h₁, h₂, by simp⟩
  have hh := one_div_le_one_div_of_le (by positivity) hb
  rw [one_div, one_div, mul_inv] at hh
  refine ⟨by positivity, ?_⟩
  rw [inv_pow]
  exact hh

theorem enlarged (hK : PowerControl T K) (N A : ℕ) :
    PowerControl T (fun x => enlargedError N A (K x)) := by
  refine ((const T (zero_le_one.trans (sampleLoss_one N A))).mul hK).down fun x hx => ?_
  rw [enlargedError_eq N A (hK.nonneg hx)]
  exact ⟨mul_nonneg (zero_le_one.trans (sampleLoss_one _ _)) (hK.nonneg hx), le_rfl⟩

theorem height (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formHeight r N a (D x) (K x) (ρ x)) := by
  have h₂ := const T (by norm_num : (0 : ℝ) ≤ 2)
  exact (h₂.mul hD).sup ((h₂.mul (hK.tests hρ r (geometryHeight N a))).add h₂)

theorem loss (hD : PowerControl T D) (hK : PowerControl T K) (r N A : ℕ) :
    PowerControl T (fun x => centralLoss r N A (D x) (K x)) := by
  have hr := const T (sq_nonneg (r : ℝ))
  have h₃ := const T (by norm_num : (0 : ℝ) ≤ 3)
  have hc := const T (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chartApproxError_nonneg N A))
  exact (hK.add (h₃.mul ((hr.mul hD).mul (hK.pow 2)))).add hc

theorem central (hD : PowerControl T D) (hK : PowerControl T K)
    (hR : PowerControl T R) (r N A : ℕ) :
    PowerControl T (fun x => centralMargin r N A (D x) (K x) (R x)) := by
  have h₁ := const T zero_le_one
  have h₂ := const T (by norm_num : (0 : ℝ) ≤ 2)
  have hc := const T (chartConstant_pos A).le
  exact ((hc.mul ((hR.add h₁).pow (A + 1))).mul (hD.loss hK r N A)).sup ((h₂.mul hR).add h₁)

theorem margin (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formMargin r N a (D x) (K x) (ρ x)) :=
  hD.central hK (hK.tests hρ r (geometryHeight N a)) r N (geometryHeight N a)

theorem size (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x =>
      formSize r (formHeight r N a (D x) (K x) (ρ x))
        (formMargin r N a (D x) (K x) (ρ x)) (K x)) := by
  have hr := const T (Nat.cast_nonneg (α := ℝ) r)
  have h₂ := const T (by norm_num : (0 : ℝ) ≤ 2)
  exact ((hr.mul (hD.height hK hρ r N a)).mul hK).add (h₂.mul (hD.margin hK hρ r N a))

end PowerControl

/-- Common upper bound for the bracket, the error and the inverse density. -/
structure GeometricCost where
  /-- Overall geometric cost allowance. -/
  T : ℝ
  /-- Entry bound for the bracket matrix. -/
  D : ℝ
  /-- Error bound on each edge. -/
  K : ℝ
  /-- Positive density parameter. -/
  d : ℝ
  bracket : 0 ≤ D ∧ D ≤ T
  error : 0 ≤ K ∧ K ≤ T
  density : 0 < d ∧ d ≤ 1
  bound : d⁻¹ ≤ T

theorem polynomial_height (r N b : ℕ) :
    ∃ C : ℕ, ∀ D K d T : ℝ, 2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T →
      0 < d → d ≤ 1 → d⁻¹ ≤ T →
      let a := physicalPower N b
      let L := enlargedError N (sampleDegree N b) K
      let ρ := CentralLift.sideSize d ^ 2
      let M := formHeight r N a D L ρ
      ρ⁻¹ ≤ T ^ C ∧ M ≤ T ^ C ∧ formSize r M (formMargin r N a D L ρ) L ≤ T ^ C := by
  have h := PowerControl.input GeometricCost.T
  have hD : PowerControl GeometricCost.T GeometricCost.D :=
    h.down (fun x _ => x.bracket)
  have hK : PowerControl GeometricCost.T GeometricCost.K :=
    h.down (fun x _ => x.error)
  have hd : PowerControl GeometricCost.T (fun x => x.d⁻¹) :=
    h.down (fun x _ => ⟨inv_nonneg.mpr x.density.1.le, x.bound⟩)
  have hρ := hd.side (fun x _ => x.density)
  have hL := hK.enlarged N (sampleDegree N b)
  have hm := hD.height hL hρ r N (physicalPower N b)
  have hs := hD.size hL hρ r N (physicalPower N b)
  obtain ⟨C, hC⟩ := hρ.sup (hm.sup hs)
  refine ⟨C, ?_⟩
  intro D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  exact max_le_iff.mp (hC ⟨T, D, K, d, ⟨hD₀, hD⟩, ⟨hK₀, hK⟩, ⟨hd₀, hd⟩, hd'⟩ hT).2
    |>.imp_right max_le_iff.mp

end Chowla.PrimeTwist.Spectrum
