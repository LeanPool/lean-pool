/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15ActualOriginalSubtypicalLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Eq16 Actual Native Negative Pressure Bound -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Finite layer cake clipped in depth at the negative field. The strict
cutoff may disagree at its single right endpoint, a Lebesgue null set. -/
theorem eq16_finite_native_clipped_layer_cake {I : Type*} [Fintype I]
    (a : I → ℝ) {u : ℝ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, min u (a i)) =
      ∫ t in Ioc (0 : ℝ) u, (eq14NativeStrictLevelCount a t : ℝ) := by
  rw [eq14_native_finite_layer_cake (fun i => min u (a i)) u
    (fun i => le_min hu (ha i)) (fun _ => min_le_left _ _)]
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  unfold eq14NativeStrictLevelCount
  have hF : Finset.univ.filter (fun i => t < min u (a i)) =
      Finset.univ.filter (fun i => t < a i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, ht.2]
  change (↑(Finset.univ.filter (fun i => t < min u (a i))).card : ℝ) = _
  rw [hF]

/-- Finite same-law negative-field pressure bound, on the very original
left profile indices used by the local Eq. (15) proof. True low modes
contribute at most 2νR^d; the high-side error is M_R log 2. -/
theorem eq16_actual_native_negative_pressure_bound {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {M L R w : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R) (hw : 0 ≤ w)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    (g : ℝ → ℝ) (m : ℕ)
    (hg : IsEq14NativeProfileAndHalfCountAt A F hA hF R g m) :
    let Z := eq10AngularSeries F (R • A) (Real.exp (-w * R))
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let J := ∫ t in Ioc (0 : ℝ) w, g t
    0 < Z ∧ J - (m : ℝ) * Real.log 2 / R^(d + 1) ≤ -Real.log Z / R^(d + 1) ∧
      -Real.log Z / R^(d + 1) ≤ J + 2 * ν / R := by
  classical
  intro Z ν J
  let Hphys := R • A
  let z := Real.exp (-w * R)
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hF
  let _ : IsFiniteMeasure (volume.restrict Hphys) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict Hphys)
  have hRp := zero_lt_one.trans_le hR
  have hRpow : 0 < R^(d + 1) := pow_pos hRp _
  obtain ⟨I, u, ell, H, he, hH, hg', hm⟩ := hg
  have hp₀ (i : I) := (eq14_actual_spatial_eigen_unit_interval F Hphys hF.measurableSet
    (hA.smul R).measurableSet u ell he i).1
  have hGap := eq15_actual_native_left_gap hd A F hF.measurableSet (hA.smul R).measurableSet
    hM hL hR hP hAb u ell he
  have hGap₀ (i : I) : 0 < 1-ell i := (Real.exp_pos _).trans_le (hGap i)
  have hp₁ (i : I) := sub_pos.mp (hGap₀ i)
  obtain ⟨hSum, hTr⟩ := eq14_actual_real_radius_spatial_trace F A hRp.le u ell he
  have hz₀ : 0 ≤ z := (Real.exp_pos _).le
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw)
    hRp.le)
  obtain ⟨hZ, hAct⟩ : 0 < Z ∧ IsPhysicalWindowAction G z (-Real.log Z) :=
    (eq10Angular_series_saturation hd hM hL hR hF.measurableSet (hA.smul R).measurableSet
      hP hAb).1 z ⟨hz₀, hz₁⟩
  have hSoft := eq15_native_soft_product_of_action G u ell he hz₀ hz₁ hZ (Real.exp_pos _)
    hp₀ hGap hSum hAct
  have hsumSoft : Summable (fun i => -Real.log (1-(1-Real.exp (-(w * R))) * ell i)) := by
    simpa only [← neg_mul] using hSoft.1.neg
  have hBd := eq15_finite_native_soft_action ell hSum hp₀ hp₁ H hH (mul_nonneg hw hRp.le) hsumSoft
  dsimp only at hBd
  have hSoftEq : -Real.log Z = ∑' i, -Real.log (1-(1-Real.exp (-(w * R))) * ell i) := by
    simpa only [← neg_mul] using hSoft.2.1
  rw [← hSoftEq, hm, hTr] at hBd
  let B := ∑ i ∈ H, min (w * R) (-Real.log (1-ell i))
  have hBase : B / R^(d + 1) = J := by
    let a (i : H) := -Real.log (1-ell i.val) / R
    have ha (i : H) : 0 ≤ a i :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hGap₀ i.val).le (sub_le_self _ (hp₀ i.val))))
        hRp.le
    have ha' (i : H) : a i * R = -Real.log (1-ell i.val) := by
      dsimp only [a]
      exact div_mul_cancel₀ _ hRp.ne'
    change (∑ i ∈ H, min (w * R) (-Real.log (1-ell i))) / R^(d + 1) =
      ∫ t in Ioc (0 : ℝ) w, g t
    rw [← H.sum_coe_sort (fun i : I => min (w * R) (-Real.log (1-ell i))), hg']
    change (∑ i : H, min (w * R) (-Real.log (1-ell i.val))) / R^(d + 1) =
      ∫ t in Ioc (0 : ℝ) w, (eq14NativeStrictLevelCount a t : ℝ) / R^d
    simp_rw [← ha', ← min_mul_of_nonneg _ _ hRp.le]
    rw [← Finset.sum_mul, pow_succ]
    have hRs : 0 < R^d := pow_pos hRp _
    have hEq (v : ℝ) : v * R / (R^d * R) = v / R^d := by field_simp [hRp.ne', hRs.ne']
    rw [hEq, eq16_finite_native_clipped_layer_cake a hw ha, integral_div]
  refine ⟨hZ, ?_, ?_⟩
  · rw [← hBase, ← sub_div]
    exact (div_le_div_iff_of_pos_right hRpow).2 hBd.1
  · have hTail : (2 * (ν * R^d)) / R^(d + 1) = 2 * ν / R := by
      rw [pow_succ]
      field_simp [hRp.ne', (pow_pos hRp d).ne']
    rw [← hBase, ← hTail, ← add_div]
    exact (div_le_div_iff_of_pos_right hRpow).2 hBd.2

end C181Broader
