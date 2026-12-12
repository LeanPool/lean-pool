/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15FiniteNativeQuotaLayerCake
import Mathlib.Tactic.FieldSimp

/-! # Eq15 Finite Normalized Quota Layer Cake -/

public section
noncomputable section
open Set Filter MeasureTheory

namespace C181Broader

/-- Exact Eq. (19) normalization: original omitted barrier sum at scale
R^(d+1) is the positive part of the strict count/R^d minus the quota/R^d.
The quotient scales use the same positive real R. -/
theorem eq15_finite_native_normalized_quota {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (C : ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haC : ∀ i, a i ≤ C)
    (J : Finset I) {z R : ℝ} (hz₀ : 0 ≤ z) (hzC : z ≤ C)
    (hin : ∀ i ∈ J, z ≤ a i) (hout : ∀ i ∉ J, a i ≤ z)
    (d : ℕ) (hR : 0 < R) :
    (∑ i ∈ Finset.univ \ J, R * a i) / R^(d + 1) =
      ∫ t in Ioc (0 : ℝ) C,
        max ((eq14NativeStrictLevelCount a t : ℝ) / R^d-(J.card : ℝ) / R^d) 0 := by
  let P := R^d
  have hP : 0 < P := pow_pos hR _
  rw [← Finset.mul_sum, pow_succ]
  have hScale (b : ℝ) : R * b / (P * R) = b / P := by field_simp [hP.ne', hR.ne']
  rw [hScale, eq15_finite_native_quota_layer_cake a C ha₀ haC J hz₀ hzC hin hout]
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    let b := (eq14NativeStrictLevelCount a t : ℝ)-(J.card : ℝ)
    change max b 0 / P = max ((eq14NativeStrictLevelCount a t : ℝ) / P-(J.card : ℝ) / P) 0
    rw [← sub_div]
    by_cases hb : 0 ≤ b
    · rw [max_eq_left hb, max_eq_left (div_nonneg hb hP.le)]
    · rw [max_eq_right (le_of_not_ge hb), zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hb) hP.le)]

/-- Top-cutoff identity for the same barrier set, with a field between the
chosen and omitted depths. It does not use a saddle point or smoothness. -/
theorem eq15_native_top_quota_clip {I : Type*} [DecidableEq I]
    (a : I → ℝ) (H J : Finset I) (hJ : J ⊆ H) {z : ℝ}
    (hin : ∀ i ∈ J, z ≤ a i) (hout : ∀ i ∈ H \ J, a i ≤ z) :
    (∑ i ∈ H, min z (a i)) - z * (J.card : ℝ) = ∑ i ∈ H \ J, a i := by
  have hSum : (∑ i ∈ H, min z (a i)) =
      (∑ i ∈ H \ J, min z (a i)) + (∑ i ∈ J, min z (a i)) :=
    (Finset.sum_sdiff hJ).symm
  have hL : (∑ i ∈ H \ J, min z (a i)) = ∑ i ∈ H \ J, a i :=
    Finset.sum_congr rfl (fun i hi => min_eq_right (hout i hi))
  have hR : (∑ i ∈ J, min z (a i)) = (J.card : ℝ) * z :=
    (Finset.sum_congr rfl (fun i hi => min_eq_left (hin i hi))).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul])
  rw [hSum, hL, hR, mul_comm (J.card : ℝ) z, add_sub_cancel_right]

end C181Broader
