/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SpeedTransfer

/-! # Reciprocal speed and the inverse comparison of elliptic data -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace SpeedChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {G : HeatKernelSpace X} {H : HeatKernelSpace Y} (T : SpeedChange G H)



omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  [BorelSpace X] [OpensMeasurableSpace Y] [SecondCountableTopology Y] [ProperSpace Y]
  [GeodesicSpace Y] [BorelSpace Y] in
theorem inverse_measure :
    G.μ = (H.μ.withDensity fun y => ENNReal.ofReal ((T.h (T.e.symm y))⁻¹ ^ 2)).map T.e.symm := by
  ext S hS
  have m : Measurable (fun y => ENNReal.ofReal ((T.h (T.e.symm y))⁻¹ ^ 2)) := by
    exact (((T.h_meas.comp T.e.symm.measurable).inv).pow_const 2).ennreal_ofReal
  rw [MeasurableEquiv.map_apply,withDensity_apply _ (T.e.symm.measurable hS),
    T.lintegral_H (T.e.symm.measurable hS) m]
  have e : T.e ⁻¹' (T.e.symm ⁻¹' S) = S := by ext; simp
  rw [e]
  have r (x) : ENNReal.ofReal (T.h x ^ 2) *
      ENNReal.ofReal ((T.h (T.e.symm (T.e x)))⁻¹ ^ 2) = 1 := by
    have := T.h_pos x
    rw [T.e.symm_apply_apply,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,
      mul_inv_cancel₀ this.ne',one_pow,ENNReal.ofReal_one]
  simp_rw [r]
  simp

/-- Reverse the speed change by inverting its identification and density. -/
noncomputable def inverse (m : ∀ f, Measurable (G.Γ f)) : SpeedChange H G where
  e := T.e.symm
  a := T.b⁻¹
  b := T.a⁻¹
  ha := inv_pos.mpr T.hb
  hab := (inv_le_inv₀ T.hb T.ha).mpr T.hab
  dist_lower y z := by
    rw [inv_mul_le_iff₀ T.hb]
    simpa using T.dist_upper (T.e.symm y) (T.e.symm z)
  dist_upper y z := by
    rw [le_inv_mul_iff₀ T.ha]
    simpa using T.dist_lower (T.e.symm y) (T.e.symm z)
  h y := (T.h (T.e.symm y))⁻¹
  h_meas := (T.h_meas.comp T.e.symm.measurable).inv
  h_lower _ := (inv_le_inv₀ T.hb (T.h_pos _)).mpr (T.h_upper _)
  h_upper _ := (inv_le_inv₀ (T.h_pos _) T.ha).mpr (T.h_lower _)
  μ_eq := T.inverse_measure
  Γ_eq f := by
    apply T.ae_H
    filter_upwards [T.Γ_eq (f ∘ T.e.symm)] with x hx
    have r : (f ∘ T.e.symm) ∘ T.e = f := by ext; simp
    rw [T.e.symm_apply_apply,hx,r]
    have := T.h_pos x
    field_simp
  Floc_iff U f := by
    have k := T.Floc_iff (T.e.symm ⁻¹' U) (f ∘ T.e.symm)
    have r : (f ∘ T.e.symm) ∘ T.e = f := by ext; simp
    have e : T.e ⁻¹' (T.e.symm ⁻¹' U) = U := by ext; simp
    rw [r,e] at k
    exact k.symm
  measurable := m

end SpeedChange
end LiYau
