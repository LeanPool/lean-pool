/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable

/-! # The slab rectangle as a strip competitor -/

public section

open IsotropicVariance IsotropicVariance.Paper Set
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Slab
open scoped ENNReal

namespace FPPFluctuations.Flat

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_rectE1_eq_preimage (n b : ℝ) :
    rectE1 n b = Pt.lon ⁻¹' Icc 0 n ∩ trv ⁻¹' Icc (-b) b := by
  ext x
  change (0 ≤ Pt.lon x ∧ Pt.lon x ≤ n ∧ |trv x| ≤ b) ↔
    (0 ≤ Pt.lon x ∧ Pt.lon x ≤ n) ∧ (-b ≤ trv x ∧ trv x ≤ b)
  rw [abs_le, and_assoc]

private theorem flat_convex_rectE1 (n b : ℝ) : Convex ℝ (rectE1 n b) := by
  let lon : Pt 1 →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))
  let transverse : Pt 1 →ₗ[ℝ] ℝ :=
    { toFun := trv
      map_add' := fun x y => Pt.tr_add_apply x y 0
      map_smul' := fun c x => Pt.tr_smul_apply c x 0 }
  rw [flat_rectE1_eq_preimage]
  exact ((convex_Icc 0 n).linear_preimage lon).inter
    ((convex_Icc (-b) b).linear_preimage transverse)

/-- The rectangle of `slab` is a strip competitor (l.421, l.806): `F(0) ≤ T_{rect}(0, n e₁)`. -/
theorem flatRV_le_setTime_rectE1 (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M) (ω : X.Ω)
    {n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    flatRV X M n 0 ω ≤ X.setTime M (rectE1 n b) ω 0 (n • e₁) := by
  let sl : Paper.Slab 1 := e1Slab 0 n
  let y : terminal n := ⟨n • e₁, by change Pt.lon (n • e₁) = n; simp⟩
  have hzero : pt 0 0 = 0 := by simp [pt, Pt.mk]
  have hle : flatRV X M n 0 ω ≤ X.slabTime M sl ω 0 (n • e₁) := by
    change (⨅ z : terminal n, stripDist M (X.ρ ω) n (pt 0 0) z) ≤ _
    rw [hzero]
    exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩ y
  have hclosed : IsClosed (rectE1 n b) := by
    rw [flat_rectE1_eq_preimage]
    exact (isClosed_Icc.preimage Pt.continuous_lon).inter
      (isClosed_Icc.preimage (Infra.Slab.continuous_tr_apply 0))
  have hsub : rectE1 n b ⊆ sl.set := by
    rw [show sl = e1Slab 0 n from rfl, e1Slab_set, zero_add]
    exact fun _ hx => ⟨hx.1, hx.2.1⟩
  have hstart : (0 : Pt 1) ∈ rectE1 n b := by
    simp [rectE1, trv, hn.le, hb]
  have hend : (n • e₁ : Pt 1) ∈ rectE1 n b := by
    simp [rectE1, trv, hn.le, hb]
  rw [← congrFun (congrFun (X.setTime_slab sl hn M ω) 0) (n • e₁)] at hle
  exact hle.trans (X.setTime_le_setTime hM hclosed (flat_convex_rectE1 n b) hsub ω hstart hend)

end FPPFluctuations.Flat
