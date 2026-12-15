/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic mass bound for decreasing reciprocal weights

A bounded density with fixed mass maximizes the reciprocal-weight integral by
filling the lowest energies first.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace C149

private theorem integral_inv_Ico (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    (∫ x in Ico a c, x⁻¹) = Real.log (c / a) := by
  rw [integral_Ico_eq_integral_Ioc, ← integral_of_le hac]
  exact integral_inv_of_pos ha (lt_of_lt_of_le ha hac)

private theorem integral_const_Ico (a c : ℝ) (hac : a ≤ c) :
    (∫ _x in Ico a c, (1 : ℝ)) = c - a := by
  rw [integral_Ico_eq_integral_Ioc, ← integral_of_le hac]
  simp

/-- The decreasing reciprocal weight is maximized by filling the lowest energies first. -/
theorem log_weight_le_log_mass
    (f : ℝ → ℝ) (a X : ℝ) (ha : 0 < a) (hX : 0 ≤ X)
    (hf : IntegrableOn f (Ici a))
    (h01 : ∀ x ∈ Ici a, 0 ≤ f x ∧ f x ≤ 1)
    (hMass : (∫ x in Ici a, f x) ≤ X) :
    (∫ x in Ici a, f x / x) ≤ Real.log (1 + X / a) := by
  have hfw : IntegrableOn (fun x => f x / x) (Ici a) := by
    have hmeas : AEStronglyMeasurable (fun x => f x / x) (volume.restrict (Ici a)) := by
      have hmi : AEStronglyMeasurable (fun x : ℝ => x⁻¹) (volume.restrict (Ici a)) :=
        (measurable_id.inv).aestronglyMeasurable
      convert hf.aestronglyMeasurable.mul hmi using 1
      funext x
      simp [div_eq_mul_inv]
    apply (hf.mul_const a⁻¹).mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hfx : 0 ≤ f x := (h01 x hx).1
    have hax : a ≤ x := hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hax
    have hinv : x⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hxpos ha).2 hax
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hfx, abs_of_pos hxpos,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hfx
  let c := a + X
  have hac : a ≤ c := by dsimp [c]; linarith
  have hc : 0 < c := lt_of_lt_of_le ha hac
  have hcinv : c ≠ 0 := ne_of_gt hc
  have hfinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ico a c) := by
    have hci : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a c) := by
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact hci.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hfearly : IntegrableOn f (Ico a c) := hf.mono_set Ico_subset_Ici_self
  have hftail : IntegrableOn f (Ici c) := hf.mono_set (Ici_subset_Ici.mpr hac)
  have hwearly : IntegrableOn (fun x => f x / x) (Ico a c) :=
    hfw.mono_set Ico_subset_Ici_self
  have hwtail : IntegrableOn (fun x => f x / x) (Ici c) :=
    hfw.mono_set (Ici_subset_Ici.mpr hac)
  have hconst : IntegrableOn (fun _x : ℝ => c⁻¹) (Ico a c) := by
    exact integrableOn_const (ne_of_lt measure_Ico_lt_top)
  have hgearly : IntegrableOn (fun x => x⁻¹ - c⁻¹ + f x * c⁻¹) (Ico a c) :=
    (hfinv.sub hconst).add (hfearly.mul_const _)
  have hgtail : IntegrableOn (fun x => f x * c⁻¹) (Ici c) := hftail.mul_const _
  have hearly : (∫ x in Ico a c, f x / x) ≤
      ∫ x in Ico a c, (x⁻¹ - c⁻¹ + f x * c⁻¹) := by
    apply setIntegral_mono_on hwearly hgearly measurableSet_Ico
    intro x hx
    have hxa : a ≤ x := hx.1
    have hxc : x ≤ c := hx.2.le
    have hxpos : 0 < x := lt_of_lt_of_le ha hxa
    have hfx := (h01 x (Ico_subset_Ici_self hx)).2
    have hnon := (h01 x (Ico_subset_Ici_self hx)).1
    have hprod : 0 ≤ (1 - f x) * (c - x) := mul_nonneg (by linarith) (by linarith)
    rw [div_eq_mul_inv]
    field_simp
    nlinarith
  have htail : (∫ x in Ici c, f x / x) ≤
      ∫ x in Ici c, f x * c⁻¹ := by
    apply setIntegral_mono_on hwtail hgtail measurableSet_Ici
    intro x hx
    have hfx := (h01 x ((Ici_subset_Ici.mpr hac) hx)).1
    have hcx : c ≤ x := hx
    have hxx : 0 < x := lt_of_lt_of_le hc hcx
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hxx hc).2 hcx) hfx
  have hsplitf : (∫ x in Ici a, f x) =
      (∫ x in Ico a c, f x) + (∫ x in Ici c, f x) := by
    have := integral_Ici_sub_Ici hf hac
    linarith
  have hsplitw : (∫ x in Ici a, f x / x) =
      (∫ x in Ico a c, f x / x) + (∫ x in Ici c, f x / x) := by
    have := integral_Ici_sub_Ici hfw hac
    linarith
  have hgearly_eval : (∫ x in Ico a c, (x⁻¹ - c⁻¹ + f x * c⁻¹)) =
      Real.log (c / a) - X * c⁻¹ + (∫ x in Ico a c, f x) * c⁻¹ := by
    have hcconst : (∫ _x in Ico a c, c⁻¹) = X * c⁻¹ := by
      rw [show (fun _x : ℝ => c⁻¹) = (fun _x : ℝ => (1 : ℝ) * c⁻¹) by funext; simp,
        MeasureTheory.integral_mul_const, integral_const_Ico a c hac]
      simp [c]
    calc
      (∫ x in Ico a c, (x⁻¹ - c⁻¹ + f x * c⁻¹)) =
          (∫ x in Ico a c, x⁻¹ - c⁻¹) +
          (∫ x in Ico a c, f x * c⁻¹) :=
        MeasureTheory.integral_add (hfinv.sub hconst) (hfearly.mul_const _)
      _ = Real.log (c / a) - X * c⁻¹ + (∫ x in Ico a c, f x) * c⁻¹ := by
        rw [MeasureTheory.integral_sub hfinv hconst,
          MeasureTheory.integral_mul_const, integral_inv_Ico a c ha hac, hcconst]
  have hgtail_eval : (∫ x in Ici c, f x * c⁻¹) =
      (∫ x in Ici c, f x) * c⁻¹ := by rw [MeasureTheory.integral_mul_const]
  calc
    (∫ x in Ici a, f x / x) =
        (∫ x in Ico a c, f x / x) + (∫ x in Ici c, f x / x) := hsplitw
    _ ≤ (∫ x in Ico a c, (x⁻¹ - c⁻¹ + f x * c⁻¹)) +
        (∫ x in Ici c, f x * c⁻¹) := add_le_add hearly htail
    _ = Real.log (c / a) + ((∫ x in Ici a, f x) - X) * c⁻¹ := by
      rw [hgearly_eval, hgtail_eval, hsplitf]
      ring
    _ ≤ Real.log (c / a) := by
      have : ((∫ x in Ici a, f x) - X) * c⁻¹ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hMass) (le_of_lt (inv_pos.mpr hc))
      linarith
    _ = Real.log (1 + X / a) := by
      congr 1
      dsimp [c]
      field_simp

end C149
