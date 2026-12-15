/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringJointBridgeGaussian
public import LeanPool.C173.C173SpringKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Bridge Kernel Sign -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace C173.SpringBridge

/-- Continuity in the true nonnegative lag of the printed spring
derivative. Its values are the genuine derivative of the two-mode
kernel with physical multiplicities 6 and 9. -/
theorem spring_two_time_derivative_continuous (α k : ℝ) (hα : 0 < α) (hk : 0 ≤ k) :
    Continuous (fun u : ℝ => deriv (C173.SpringProfile.twoTimeKernel α u) k) := by
  let A := α + 4 * k
  let B := α + 8 * k
  have hA : 0 < A := add_pos_of_pos_of_nonneg hα (mul_nonneg (by norm_num) hk)
  have hB : 0 < B := add_pos_of_pos_of_nonneg hα (mul_nonneg (by norm_num) hk)
  have hc4 : HasDerivAt (fun j : ℝ => α + 4 * j) 4 k := by
    simpa using ((hasDerivAt_id k).const_mul (4 : ℝ)).const_add α
  have hc8 : HasDerivAt (fun j : ℝ => α + 8 * j) 8 k := by
    simpa using ((hasDerivAt_id k).const_mul (8 : ℝ)).const_add α
  let D (x r : ℝ) := (-(2 * α * ((x + α)/x)/x ^ 2)-2 * r * ((x + α)/x) ^ 2) * Real.exp (-2 * x * r)
  have he (r : ℝ) : deriv (C173.SpringProfile.twoTimeKernel α r) k =
      6 * (D A r * 4) + 9 * (D B r * 8) := by
    have d4 := (C173.SpringProfile.darkMode_derivative α r A hA).comp k hc4
    have d8 := (C173.SpringProfile.darkMode_derivative α r B hB).comp k hc8
    exact ((d4.const_mul 6).add (d8.const_mul 9)).deriv
  simp_rw [he]
  unfold D
  fun_prop

/-- Original (E6) pairing sign on the physical horizon for the genuine
stationary-OU bridge-covariance bumps. Nonempty interior rectangles
provide the actual positive-measure support, not a supplied witness. -/
theorem actual_bright_bridge_spring_integral_neg {α T κ τ a b c p q r : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hκ : 0 ≤ κ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hsep : c ≤ p)
    (hpq : p < q) (hqr : q < r) (hr : r < τ) :
    let h₁ := brightBridgeCovariance α T a b c
    let h₂ := brightBridgeCovariance α T p q r
    let ν := (volume : Measure (ℝ × ℝ)).restrict (Icc 0 τ ×ˢ Icc 0 τ)
    (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
      deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν) < 0 := by
  let h₁ := brightBridgeCovariance α T a b c
  let h₂ := brightBridgeCovariance α T p q r
  let X := Icc (0 : ℝ) τ ×ˢ Icc (0 : ℝ) τ
  let ν := (volume : Measure (ℝ × ℝ)).restrict X
  let U := {x | 0 < h₁ x} ∩ Ioo (0 : ℝ) τ
  let V := {x | 0 < h₂ x} ∩ Ioo (0 : ℝ) τ
  have c₁ : Continuous h₁ := bright_bridge_covariance_continuous α T a b c
  have c₂ : Continuous h₂ := bright_bridge_covariance_continuous α T p q r
  have bU : b ∈ U := ⟨bright_bridge_covariance_middle_pos hα hT hab hbc,
    ha.trans hab, hbc.trans_le (hsep.trans (hpq.trans (hqr.trans hr)).le)⟩
  have qV : q ∈ V := ⟨bright_bridge_covariance_middle_pos hα hT hpq hqr,
    ((ha.trans (hab.trans hbc)).trans_le hsep).trans hpq, hqr.trans hr⟩
  have oU : IsOpen U := (isOpen_lt continuous_const c₁).inter isOpen_Ioo
  have oV : IsOpen V := (isOpen_lt continuous_const c₂).inter isOpen_Ioo
  have hUV : U ×ˢ V ⊆ X :=
    Set.prod_mono (fun _ hx => Ioo_subset_Icc_self hx.2) (fun _ hx => Ioo_subset_Icc_self hx.2)
  have hPos : 0 < ν (U ×ˢ V) := by
    change 0 < (volume : Measure (ℝ × ℝ)).restrict X (U ×ˢ V)
    rw [Measure.restrict_apply (oU.measurableSet.prod oV.measurableSet),
      inter_eq_left.mpr hUV, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (oU.measure_ne_zero _ ⟨b, bU⟩)
      (oV.measure_ne_zero _ ⟨q, qV⟩)
  have hs : U ×ˢ V ⊆ Function.support (fun z : ℝ × ℝ => h₁ z.1 ^ 2 * h₂ z.2 ^ 2) := by
    intro z hz
    exact (mul_pos (pow_pos hz.1.1 _) (pow_pos hz.2.1 _)).ne'
  have cD : Continuous (fun z : ℝ × ℝ =>
      deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ) :=
    (spring_two_time_derivative_continuous α κ hα hκ).comp (continuous_fst.sub continuous_snd).abs
  have cW : Continuous (fun z : ℝ × ℝ =>
      h₁ z.1 ^ 2 * h₂ z.2 ^ 2 * deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ) :=
    (((c₁.comp continuous_fst).pow 2).mul ((c₂.comp continuous_snd).pow 2)).mul cD
  exact C173.SpringProfile.two_bump_pairing_neg ν hα hκ h₁ h₂
    (hPos.trans_le (measure_mono hs))
    (cW.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

end C173.SpringBridge
