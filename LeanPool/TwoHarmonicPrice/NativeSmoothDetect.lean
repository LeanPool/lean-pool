/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSmoothWaves

/-! # Native Smooth Detect -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

/-- Gives the product of the torus and selector Haar measures. -/
abbrev μ :=
  haar.prod selectorHaar
theorem int {f : Pt → ℂ} (c : Continuous f) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrates the product of a fixed mode and a continuous function. -/
def coeff (χ : Space) : Space →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (show Space →ₗ[ℂ] ℂ from
      { toFun := fun f => ∫ q, χ q * f q ∂μ
        map_add' := fun f g => by
          simp only [ContinuousMap.add_apply, mul_add]
          exact
            integral_add (int (χ.continuous.mul f.continuous))
              (int (χ.continuous.mul g.continuous))
        map_smul' := fun c f => by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← integral_const_mul, mul_left_comm c] })
    ‖χ‖
    (fun f => by
      have h :=
        norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => χ q * f q)
          (ae_of_all _ fun q =>
            (norm_mul _ _).trans_le
              (mul_le_mul (χ.norm_coe_le_norm q) (f.norm_coe_le_norm q) (norm_nonneg _)
                (norm_nonneg _)))
      simpa using h)

theorem coeff_apply (χ g : Space) : coeff χ g = ∫ q, χ q * g q ∂μ :=
  rfl

theorem detect {A B : Space} (h : ∀ χ ∈ modes, coeff χ A = coeff χ B) : A 0 = B 0 := by
  let f := A - B
  have hker : Submodule.span ℂ modes ≤ (coeff f).ker := by
    apply Submodule.span_le.mpr
    intro χ hχ
    change coeff f χ = 0
    rw [coeff_apply,
      show (fun q => f q * χ q) = (fun q => χ q * f q) from funext fun q => mul_comm _ _, ←
      coeff_apply]
    simp [f, h χ hχ]
  have ha : (⊤ : Submodule ℂ Space) ≤ (coeff f).ker := by
    rw [← dense]
    exact Submodule.topologicalClosure_minimal _ hker (coeff f).isClosed_ker
  have k : coeff f (star f) = 0 :=
    ha (show star f ∈ (⊤ : Submodule ℂ Space) from Submodule.mem_top)
  rw [coeff_apply] at k
  have a : (∫ q, ‖f q‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero, ← k]
    exact
      integral_congr_ae
        (ae_of_all _ fun q => by
          change ((‖f q‖ ^ 2 : ℝ) : ℂ) = f q * conj (f q)
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
  by_contra ne
  have n : f 0 ≠ 0 := sub_ne_zero.mpr ne
  have c := f.continuous.norm.pow 2
  exact
    (integral_pos_of_integrable_nonneg_ne_zero (μ := μ) c
          (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr n))).ne'
      a

end Smooth
end C201.AppendixB.Selector.Common.Restart
