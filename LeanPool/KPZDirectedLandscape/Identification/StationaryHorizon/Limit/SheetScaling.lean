/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Scaling
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface
import Mathlib.Basic.Real.Pointwise

/-! # Scaling of the metric composition (memo SH15, deterministic part)

For `κ = d^{1/3}` and `ρ = d^{-2/3}` the sheet of duration `d` is `κ S (ρ x, ρ y)`, and
`f ◇ (κ S (ρ ·, ρ ·)) = κ (tilde(f) ◇ S)(ρ ·)` with `tilde(f) u = κ⁻¹ f (ρ⁻¹ u)`. -/

public section

open MeasureTheory Set
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL

theorem supConv_scaleSheet {d : ℝ} (hd : 0 < d) (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    supConv f (continuumLandscapeScaleSheet d hd S) y = d ^ ((1 : ℝ) / 3) *
      supConv (rescaleBrownianPath (d ^ (-(2 : ℝ) / 3))⁻¹ (d ^ ((1 : ℝ) / 3))⁻¹ f) S
        (d ^ (-(2 : ℝ) / 3) * y) := by
  have hκ : 0 < d ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  have hρ : 0 < d ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  simp only [supConv, sSup_range]
  rw [Real.mul_iSup_of_nonneg hκ.le]
  refine (Equiv.iSup_congr (Equiv.mulLeft₀ _ hρ.ne') fun x => ?_)
  change d ^ ((1 : ℝ) / 3) * ((d ^ ((1 : ℝ) / 3))⁻¹ * f ((d ^ (-(2 : ℝ) / 3))⁻¹ *
      (d ^ (-(2 : ℝ) / 3) * x)) + S (d ^ (-(2 : ℝ) / 3) * x, d ^ (-(2 : ℝ) / 3) * y)) =
    f x + d ^ ((1 : ℝ) / 3) * S (x * d ^ (-(2 : ℝ) / 3), y * d ^ (-(2 : ℝ) / 3))
  rw [inv_mul_cancel_left₀ hρ.ne', mul_add, mul_inv_cancel_left₀ hκ.ne', mul_comm x, mul_comm y]

theorem supConvCentered_scaleSheet {d : ℝ} (hd : 0 < d) (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) :
    supConvCentered f (continuumLandscapeScaleSheet d hd S) =
      rescaleBrownianPath (d ^ (-(2 : ℝ) / 3)) (d ^ ((1 : ℝ) / 3))
        (supConvCentered
          (rescaleBrownianPath (d ^ (-(2 : ℝ) / 3))⁻¹ (d ^ ((1 : ℝ) / 3))⁻¹ f) S) := by
  have hκ : 0 < d ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  have hρ : 0 < d ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hd _
  set κ := d ^ ((1 : ℝ) / 3)
  set ρ := d ^ (-(2 : ℝ) / 3)
  set F := rescaleBrownianPath ρ⁻¹ κ⁻¹ f
  have key (y : ℝ) : supConv f (continuumLandscapeScaleSheet d hd S) y -
      supConv f (continuumLandscapeScaleSheet d hd S) 0 =
      κ * (supConv F S (ρ * y) - supConv F S 0) := by
    rw [supConv_scaleSheet hd, supConv_scaleSheet hd, mul_zero]
    ring
  by_cases hc : Continuous fun y => supConv F S y - supConv F S 0
  · have hc' : Continuous fun y => supConv f (continuumLandscapeScaleSheet d hd S) y -
        supConv f (continuumLandscapeScaleSheet d hd S) 0 := by
      rw [funext key]
      exact continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
    ext y
    simp only [supConvCentered, dite_eq_left hc, dite_eq_left hc', rescale_apply,
      ContinuousMap.coe_mk, key]
  · have hc' : ¬ Continuous fun y => supConv f (continuumLandscapeScaleSheet d hd S) y -
        supConv f (continuumLandscapeScaleSheet d hd S) 0 := by
      intro h
      refine hc ?_
      have e : (fun y => supConv F S y - supConv F S 0) = fun y => κ⁻¹ *
          (supConv f (continuumLandscapeScaleSheet d hd S) (ρ⁻¹ * y) -
            supConv f (continuumLandscapeScaleSheet d hd S) 0) := by
        funext y
        rw [key, mul_inv_cancel_left₀ hρ.ne', inv_mul_cancel_left₀ hκ.ne']
      rw [e]
      exact continuous_const.mul (h.comp (continuous_const.mul continuous_id))
    simp only [supConvCentered, dite_eq_right hc, dite_eq_right hc', rescale_zero]

theorem measurable_scaleSheet {d : ℝ} (hd : 0 < d) :
    Measurable (continuumLandscapeScaleSheet d hd) :=
  ContinuousMap.measurable_iff_eval.2 fun p => (ContinuousMap.measurable_eval
    (p.1 * d ^ (-(2 : ℝ) / 3), p.2 * d ^ (-(2 : ℝ) / 3))).const_mul (d ^ ((1 : ℝ) / 3))

theorem scaleSheet_inv {d e : ℝ} (hd : 0 < d) (he : 0 < e) (h : e * d = 1)
    (S : C(ℝ × ℝ, ℝ)) :
    continuumLandscapeScaleSheet e he (continuumLandscapeScaleSheet d hd S) = S := by
  have h1 (r : ℝ) : e ^ r * d ^ r = 1 := by
    rw [← Real.mul_rpow he.le hd.le, h, Real.one_rpow]
  ext p
  change e ^ ((1 : ℝ) / 3) * (d ^ ((1 : ℝ) / 3) *
    S (p.1 * e ^ (-(2 : ℝ) / 3) * d ^ (-(2 : ℝ) / 3),
      p.2 * e ^ (-(2 : ℝ) / 3) * d ^ (-(2 : ℝ) / 3))) = S p
  rw [← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one, mul_assoc, h1, mul_one]

/-- The duration scaling as a measurable equivalence. -/
@[expose] noncomputable def scaleSheetEquiv {d : ℝ} (hd : 0 < d) : C(ℝ × ℝ, ℝ) ≃ᵐ C(ℝ × ℝ, ℝ) where
  toFun := continuumLandscapeScaleSheet d hd
  invFun := continuumLandscapeScaleSheet d⁻¹ (inv_pos.2 hd)
  left_inv := scaleSheet_inv hd (inv_pos.2 hd) (inv_mul_cancel₀ hd.ne')
  right_inv := scaleSheet_inv (inv_pos.2 hd) hd (mul_inv_cancel₀ hd.ne')
  measurable_toFun := measurable_scaleSheet hd
  measurable_invFun := measurable_scaleSheet (inv_pos.2 hd)

theorem scaleSheetEquiv_apply {d : ℝ} (hd : 0 < d) (S : C(ℝ × ℝ, ℝ)) :
    scaleSheetEquiv hd S = continuumLandscapeScaleSheet d hd S := rfl

end KPZIdentification.StationaryHorizon
