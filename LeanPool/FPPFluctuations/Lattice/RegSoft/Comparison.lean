/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Round

/-!
# Testing soft minimizers with flat crossings

A flat minimizer gives an upper bound on the soft cost. In the other direction
a connection into a soft minimizer provides a competitor in the longer strip.
-/

public section

open MeasureTheory CurvatureVariance Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

theorem reg_soft_round_offset (t h : ℝ) (a : ℤ) :
    |regOffset t h a (round (t * (a : ℝ) + h))| ≤ 1 / 2 := by
  rw [regOffset, sub_sub, abs_sub_comm]
  exact abs_sub_round _

theorem reg_soft_le_flat (μ : PtNorm 1) (t b M h q : ℝ) (hq : 0 < q)
    {a a' : ℤ} (ha : 2 ≤ |a' - a|) (x z : ℤ) (ω : Config 1)
    (hbot : ⊥ < regSoft μ t b M h q hq a a' ω)
    (hz : regFlat μ t b a a' x ω = regStripCost μ t b a a' x z ω) :
    (regSoft μ t b M h q hq a a' ω).toReal ≤
      q⁻¹ * (regFlat μ t b a a' x ω).toReal + M * |regOffset t h a x| / q ^ 2 := by
  rw [hz]
  apply EReal.toReal_le_toReal (y := ((_ : ℝ) : EReal)) _ hbot.ne' (EReal.coe_ne_top _)
  rw [EReal.coe_add, EReal.coe_mul, regStripCost_real_coe μ t b ha]
  exact (iInf_le _ x).trans (iInf_le _ z)

theorem reg_soft_flat_le_concat (μ : PtNorm 1) (t b : ℝ)
    {a₀ a a' : ℤ} (hor : (a₀ ≤ a ∧ a ≤ a') ∨ (a' ≤ a ∧ a ≤ a₀))
    (h₁ : 2 ≤ |a - a₀|) (h₂ : 2 ≤ |a' - a|) (h₃ : 2 ≤ |a' - a₀|)
    (x₀ x z : ℤ) (ω : Config 1) (hbot : ⊥ < regFlat μ t b a₀ a' x₀ ω) :
    (regFlat μ t b a₀ a' x₀ ω).toReal ≤
      (regStripCost μ t b a₀ a x₀ x ω).toReal + (regStripCost μ t b a a' x z ω).toReal := by
  let T (l r x y : ℤ) := stripTime (min l r) (max l r) ω (vtx l x) (vtx r y)
  have hle : T a₀ a' x₀ z ≤ T a₀ a x₀ x + T a a' x z := by
    refine (stripTime_triangle _ _ ω _ (vtx a x) _).trans (add_le_add ?_ ?_)
    · exact stripTime_anti (by omega) (by omega) ω _ _
    · exact stripTime_anti (by omega) (by omega) ω _ _
  have hfin (l r x y : ℤ) (hw : 2 ≤ |r - l|) : T l r x y < ⊤ :=
    stripTime_lt_top (reg_strip_width_ge_two hw) ω
      (reg_vtx_mem_strip_left l r x) (reg_vtx_mem_strip_right l r y)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(hfin _ _ _ _ h₁).ne, (hfin _ _ _ _ h₂).ne⟩) hle
  rw [ENNReal.toReal_add (hfin _ _ _ _ h₁).ne (hfin _ _ _ _ h₂).ne] at h
  have hc : regForwardCharge μ t b a₀ a' x₀ z =
      regForwardCharge μ t b a₀ a x₀ x + regForwardCharge μ t b a a' x z := by
    rcases hor with ⟨h₀, h'⟩ | ⟨h', h₀⟩
    · simp only [regForwardCharge, ite_eq_left h₀, ite_eq_left h', ite_eq_left (h₀.trans h'),
        regLinear_vtx]
      ring
    · have hnot₁ : ¬ a₀ ≤ a := by
        rw [abs_of_nonpos (sub_nonpos.mpr h₀)] at h₁
        omega
      have hnot₂ : ¬ a ≤ a' := by
        rw [abs_of_nonpos (sub_nonpos.mpr h')] at h₂
        omega
      have hnot₃ : ¬ a₀ ≤ a' := by omega
      simp only [regForwardCharge, ite_eq_right hnot₁, ite_eq_right hnot₂, ite_eq_right hnot₃,
        regLinear_vtx]
      ring
  refine (EReal.toReal_le_toReal (iInf_le _ z) hbot.ne' ?_).trans ?_
  · rw [regStripCost_eq_coe μ t b h₃]
    exact EReal.coe_ne_top _
  · rw [regStripCost_eq_coe μ t b h₃, regStripCost_eq_coe μ t b h₁,
      regStripCost_eq_coe μ t b h₂, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
    change (T a₀ a' x₀ z).toReal - _ ≤ (T a₀ a x₀ x).toReal - _ + ((T a a' x z).toReal - _)
    rw [hc]
    linarith only [h]

theorem reg_soft_integrable_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hf₂ : Integrable (fun ω => (f ω) ^ 2) P) : Integrable f P := by
  refine (hf₂.add (integrable_const 1)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  change |f ω| ≤ (f ω) ^ 2 + 1
  nlinarith only [sq_nonneg (|f ω| - 1), sq_abs (f ω)]

theorem reg_soft_sq_of_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hf₄ : Integrable (fun ω => |f ω| ^ 4) P) :
    Integrable (fun ω => (f ω) ^ 2) P ∧
      (∫ ω, (f ω) ^ 2 ∂P) ≤ (∫ ω, |f ω| ^ 4 ∂P) + 1 := by
  have hbound (ω : Ω) : (f ω) ^ 2 ≤ |f ω| ^ 4 + 1 := by
    rw [show |f ω| ^ 4 = ((f ω) ^ 2) ^ 2 by rw [← sq_abs (f ω)]; ring]
    nlinarith only [sq_nonneg ((f ω) ^ 2 - 1)]
  have hi := hf₄.add (integrable_const (1 : ℝ))
  have hi₂ : Integrable (fun ω => (f ω) ^ 2) P :=
    hi.mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound ω)
  refine ⟨hi₂, (integral_mono hi₂ hi hbound).trans_eq ?_⟩
  change (∫ ω, |f ω| ^ 4 + 1 ∂P) = _
  rw [integral_add hf₄ (integrable_const _)]
  simp

theorem reg_soft_sq_of_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G X Z : Ω → ℝ} (hmG : Measurable G)
    (hX : Integrable (fun ω => (X ω) ^ 2) P) (hZ : Integrable (fun ω => (Z ω) ^ 2) P)
    (hbound : ∀ᵐ ω ∂P, -Z ω ≤ G ω ∧ G ω ≤ X ω + 1) :
    Integrable (fun ω => (G ω) ^ 2) P ∧
      (∫ ω, (G ω) ^ 2 ∂P) ≤
        (∫ ω, (Z ω) ^ 2 ∂P) + 2 * (∫ ω, (X ω) ^ 2 ∂P) + 2 := by
  have hi := (hZ.add (hX.const_mul 2)).add (integrable_const (2 : ℝ))
  have hle : ∀ᵐ ω ∂P, G ω ^ 2 ≤ Z ω ^ 2 + 2 * X ω ^ 2 + 2 := by
    filter_upwards [hbound] with ω ⟨hl, hu⟩
    rcases le_total 0 (G ω) with hg | hg
    · have h := pow_le_pow_left₀ hg hu 2
      nlinarith only [h, sq_nonneg (X ω - 1), sq_nonneg (Z ω)]
    · have h := pow_le_pow_left₀ (neg_nonneg.mpr hg) (neg_le.mp hl) 2
      nlinarith only [h, sq_nonneg (X ω)]
  have hiG : Integrable (fun ω => (G ω) ^ 2) P :=
    hi.mono' (hmG.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hle] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  refine ⟨hiG, (integral_mono_ae hiG hi hle).trans_eq ?_⟩
  have hf₁ : Integrable (fun ω => Z ω ^ 2 + 2 * X ω ^ 2) P := hZ.add (hX.const_mul 2)
  change (∫ ω, Z ω ^ 2 + 2 * X ω ^ 2 + 2 ∂P) = _
  rw [integral_add hf₁ (integrable_const _)]
  rw [integral_add hZ (show Integrable (fun ω => 2 * X ω ^ 2) P from hX.const_mul 2),
    integral_const_mul]
  simp

end FPPLattice

end
