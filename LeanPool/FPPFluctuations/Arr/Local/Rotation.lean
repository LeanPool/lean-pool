/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Euclid
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic

/-! # Reduction of the single-pair prelimit law to the axial law -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory FPPFluctuations.Strip

namespace FPPFluctuations.Arr

universe u

private theorem axial_pt (t : ℝ) : pt t 0 = t • (e₁ : Pt 1) := by
  simp [pt, Pt.mk, e₁, ← WithLp.toLp_smul]

/-- Rotation and translation invariance (l.282 last sentence): the prelimit field at one spatial
pair is, in law, an axial field of the same Euclidean length plus a deterministic correction. -/
theorem map_prelimReal_eq_axial (X : Setting.{u} 1) {L A : ℝ} (hL : 0 < L) (_hA : 0 < A)
    (u v x y : ℝ) :
    X.P.map (fun ω => prelimReal X L A ω u v (x, y)) =
      X.P.map (fun ω => prelimReal X L A ω 0
          (dist (pt (u * L) (x * arrW L A)) (pt (v * L) (y * arrW L A)) / L) (0, 0) +
        eucCorr L A u v x y) := by
  let a := pt (u * L) (x * arrW L A)
  let b := pt (v * L) (y * arrW L A)
  let s := dist a b
  let f (z : ℝ) := (z - (v - u) * L) / A
  have hf : Measurable f := (measurable_id.sub_const _).div_const _
  have hpass := Proofs.Profiles.map_passTime_eq_map_TRV (X := X) (by decide : 1 ≤ (1 : ℕ)) a b
  have hm := Infra.TimeConstant.aestronglyMeasurable_passTime X a b
  have hm' := (Infra.TimeConstant.integrable_TRV X s).aemeasurable
  calc
    _ = (X.P.map (fun ω => X.passTime ω a b)).map f :=
      (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hm.aemeasurable).symm
    _ = (X.P.map (X.TRV s)).map f := congrArg (Measure.map f) hpass
    _ = X.P.map (f ∘ X.TRV s) :=
      AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hm'
    _ = _ := by
      congr 1
      funext ω
      simp only [Function.comp_apply, f, prelimReal, eucCorr, zero_mul, sub_zero, axial_pt,
        zero_smul, div_mul_cancel₀ _ hL.ne', Setting.TRV]
      change (X.passTime ω 0 (s • e₁) - (v - u) * L) / A =
        (X.passTime ω 0 (s • e₁) - s) / A + (s - (v - u) * L) / A
      ring

end FPPFluctuations.Arr
