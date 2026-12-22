/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import LeanPool.LiYau.Form.UniformLY

/-! # Global doubling forces a trivial modular character -/

@[expose] public section

open MeasureTheory Measure Metric
namespace LiYau
open FormData.IsDirichlet
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsIsometricSMul X X] {μ : Measure X} [μ.IsHaarMeasure] {c : ℝ}
  (k : ∀ r : ℝ, μ (ball 1 r) < ⊤) (Dbl : ∀ r > 0, VolumeBound μ r c)
include k Dbl

theorem modular_bound (z : X) : (modularCharacter z : ℝ) ≤ c := by
  let r := dist 1 z + 1
  have hr : 0 < r := by unfold r; positivity
  have e : (fun x => x*z) ⁻¹' ball 1 r ⊆ ball 1 (2*r) := by
    intro x hx
    have i := dist_mul_left x 1 z
    rw [mul_one] at i
    change x*z ∈ ball 1 r at hx
    rw [mem_ball]
    have g : dist 1 z < r := by unfold r;linarith
    linarith [mem_ball.mp hx,dist_triangle x (x*z) 1]
  have t := (measure_mono e).trans (Dbl r hr 1 r hr le_rfl)
  rw [← Measure.map_apply (show Measurable (fun x : X => x*z) by fun_prop) measurableSet_ball,
    isMulLeftInvariant_eq_smul (Measure.map (· * z) μ) μ,
    ← modularCharacterFun_eq_haarScalarFactor μ z,smul_apply] at t
  have q : (modularCharacter z : ENNReal) ≤ ENNReal.ofReal c :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ hr).ne' (k _).ne).mp t
  by_cases h : c < 0
  · rw [ENNReal.ofReal_eq_zero.mpr h.le] at q
    exact (not_lt_of_ge q (ENNReal.coe_pos.mpr (modularCharacterFun_pos z))).elim
  have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top q
  rwa [ENNReal.toReal_ofReal (not_lt.mp h),ENNReal.coe_toReal] at l

theorem modular_trivial (z : X) : modularCharacter z = 1 := by
  have b (x : X) : modularCharacter x ≤ 1 := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one]
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c h
    have t := modular_bound k Dbl (x^n)
    rw [map_pow,NNReal.coe_pow] at t
    exact hn.not_ge t
  apply le_antisymm (b z)
  have q := mul_le_mul_of_nonneg_left (b z⁻¹) (show 0 ≤ modularCharacter z from zero_le)
  rwa [← map_mul,mul_inv_cancel,map_one,mul_one] at q

theorem right_of_doubling : μ.IsMulRightInvariant := by
  constructor
  intro z
  rw [isMulLeftInvariant_eq_smul (Measure.map (·
    * z) μ) μ,← modularCharacterFun_eq_haarScalarFactor μ z,
    show modularCharacterFun z = 1 from modular_trivial k Dbl z,one_smul]

end LiYau
