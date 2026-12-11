/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15ActualNativeLeftPGF
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15ObservedPGFExactPayment
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15NativeDepletionChernoff
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15FiniteNativeSoftAction
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15FiniteNormalizedQuotaLayerCake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Eq15 Actual Original Quota Sandwich -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace C181Broader

/-- Literal finite Eq. (18)–(19) on the original observed law and on the
same left high-mode profile. Entropy overhead keeps its actual M_R and
k, while low modes use the true physical trace νR^d. -/
theorem eq15_actual_original_quota_sandwich {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hAb : ∀ x ∈ A, ‖x‖ ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Finset (PhysicalSpace d)) (hS : AEMeasurable (fun ω => (S ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P S
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (g : ℝ → ℝ) (m k : ℕ)
    (hg : IsEq14NativeProfileAndHalfCountAt A F hA hF R g m) (hk : k ≤ m) :
    let ρ := Measure.map (fun ω => (S ω).card) P
    let ν := volume.real A * volume.real F / (2 * Real.pi)^d
    let T := ∫ t in Ioc (0 : ℝ) (eq10EscapeRate M L), max (g t - (k : ℝ) / R^d) 0
    0 < ρ.real {k} ∧
      T - (m : ℝ) * Real.log 2 / R^(d + 1) ≤ -Real.log (ρ.real (Iic k)) / R^(d + 1) ∧
      -Real.log (ρ.real (Iic k)) / R^(d + 1) ≤ -Real.log (ρ.real {k}) / R^(d + 1) ∧
      -Real.log (ρ.real {k}) / R^(d + 1) ≤ T + ((k : ℝ) * Real.log 2 + 2 * (ν * R^d)) / R^(d + 1)
        := by
  classical
  intro ρ ν T
  let Hphys := R • A
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F
    hF
  let _ : IsFiniteMeasure (volume.restrict Hphys) :=
    isFiniteMeasure_restrict.mpr (hA.smul R).measure_lt_top.ne
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict Hphys)
  let C := eq10EscapeRate M L
  have hRp := zero_lt_one.trans_le hR
  have hRpow : 0 < R^(d + 1) := pow_pos hRp _
  obtain ⟨I, u, ell, H, he, hH, hg', hm⟩ := hg
  have hp₀ (i : I) := (eq14_actual_spatial_eigen_unit_interval F Hphys hF.measurableSet
    (hA.smul R).measurableSet u ell he i).1
  have hGap := eq15_actual_native_left_gap hd A F hF.measurableSet (hA.smul R).measurableSet
    hM hL hR hP hAb u ell he
  have hGap₀ (i : I) : 0 < 1-ell i := (Real.exp_pos _).trans_le (hGap i)
  have hp₁ (i : I) := sub_pos.mp (hGap₀ i)
  obtain ⟨hSum, hTrace⟩ := eq14_actual_real_radius_spatial_trace F A hRp.le u ell he
  have hPGF := eq15_actual_observed_left_pgf hd A F hA hF hM hL hR hP hAb P S hS law u ell he
  let a (i : H) := -Real.log (1-ell i.val) / R
  have ha₀ (i : H) : 0 ≤ a i :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hGap₀ i.val).le (sub_le_self _ (hp₀ i.val))))
      hRp.le
  have haC (i : H) : a i ≤ C := by
    have h := Real.log_le_log (Real.exp_pos _) (hGap i.val)
    rw [Real.log_exp] at h
    exact (div_le_iff₀ hRp).2 (by linarith only [h])
  have hC : 0 ≤ C := by
    unfold C eq10EscapeRate
    have hLog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hMP : 0 ≤ M := zero_le_one.trans hM
    positivity
  have hk' : k ≤ (Finset.univ : Finset H).card := by
    rwa [Finset.card_univ, Fintype.card_coe, hm]
  obtain ⟨J, z, _, hJ, hz₀, hin, hout⟩ := eq15_finite_native_top_quota a ha₀ Finset.univ k hk'
  let z₀ := min z C
  have hz₁ : 0 ≤ z₀ := le_min hz₀ hC
  have hzC : z₀ ≤ C := min_le_right _ _
  have hi (i : H) (hi : i ∈ J) : z₀ ≤ a i := (min_le_left _ _).trans (hin i hi)
  have ho (i : H) (hi : i ∉ J) : a i ≤ z₀ :=
    le_min (hout i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)) (haC i)
  let B := ∑ i ∈ Finset.univ \ J, -Real.log (1-ell i.val)
  have hNorm : B / R^(d + 1) = T := by
    have hh := eq15_finite_native_normalized_quota a C ha₀ haC J hz₁ hzC hi ho d hRp
    have hAx (i : H) : R * a i = -Real.log (1-ell i.val) := by
      dsimp only [a]
      field_simp [hRp.ne']
    rw [hJ] at hh
    simp_rw [hAx] at hh
    change B / R^(d + 1) = ∫ t in Ioc (0 : ℝ) C, max (g t - (k : ℝ) / R^d) 0
    rw [hg']
    exact hh
  have hAtom := eq15_observed_left_pattern_log_payment ell hSum hp₀ hp₁ H hH J ρ hPGF
  rw [hJ, hTrace] at hAtom
  have hRaw : -Real.log (ρ.real {k}) ≤ B + (k : ℝ) * Real.log 2 + 2 * (ν * R^d) := hAtom.2
  have hCher := eq15_native_original_depletion_chernoff A F hA hF hRp.le hz₁ P S hS law k
  let w := z₀ * R
  let y := Real.exp (-w)
  let Z := eq10AngularSeries F Hphys y
  have hy₀ : 0 ≤ y := (Real.exp_pos _).le
  have hw : 0 ≤ w := mul_nonneg hz₁ hRp.le
  have hy₁ : y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hZeq : Z = eq50NativeOriginalMomentSeries A F (-z₀) R := by
    unfold Z eq10AngularSeries eq50NativeOriginalMomentSeries y w
    rw [neg_mul]
  have hzAct := (eq10Angular_series_saturation hd hM hL hR hF.measurableSet
    (hA.smul R).measurableSet hP hAb).1 y ⟨hy₀, hy₁⟩
  obtain ⟨hZ, hAct⟩ : 0 < Z ∧ IsPhysicalWindowAction G y (-Real.log Z) := hzAct
  have hSoft := eq15_native_soft_product_of_action G u ell he hy₀ hy₁ hZ (Real.exp_pos _)
    hp₀ hGap hSum hAct
  have hSo := (eq15_finite_native_soft_action ell hSum hp₀ hp₁ H hH hw hSoft.1.neg).1
  rw [← hSoft.2.1, hm] at hSo
  let aa (i : H) := -Real.log (1-ell i.val)
  have haRaw (i : H) : R * a i = aa i := by dsimp only [a, aa]; field_simp [hRp.ne']
  have hinw (i : H) (hh : i ∈ J) : w ≤ aa i := by
    rw [← haRaw]
    change z₀ * R ≤ R * a i
    rw [mul_comm z₀ R]
    exact mul_le_mul_of_nonneg_left (hi i hh) hRp.le
  have houtw (i : H) (hh : i ∈ (Finset.univ : Finset H) \ J) : aa i ≤ w := by
    rw [← haRaw]
    change R * a i ≤ z₀ * R
    rw [mul_comm z₀ R]
    exact mul_le_mul_of_nonneg_left (ho i (Finset.mem_sdiff.1 hh).2) hRp.le
  have hClip := eq15_native_top_quota_clip aa Finset.univ J (Finset.subset_univ _) hinw houtw
  rw [hJ, H.sum_coe_sort (fun i : I => min w (-Real.log (1-ell i)))] at hClip
  have hSmallTail : 0 < ρ.real (Iic k) := hAtom.1.trans_le hCher.2.1
  have hTailRaw : -Real.log (ρ.real (Iic k)) ≥ -Real.log Z - w * (k : ℝ) := by
    have hh := Real.log_le_log hSmallTail hCher.2.2
    change Real.log (ρ.real (Iic k)) ≤ Real.log (Real.exp
      (Real.log (eq50NativeOriginalMomentSeries A F (-z₀) R) + z₀ * R * (k : ℝ))) at hh
    rw [← hZeq, Real.log_exp] at hh
    change _ ≥ -Real.log Z - (z₀ * R) * (k : ℝ)
    linarith only [hh]
  have hLeft : B-(m : ℝ) * Real.log 2 ≤ -Real.log (ρ.real (Iic k)) := by
    change (∑ i ∈ H, min w (-Real.log (1-ell i)))-w * (k : ℝ) = B at hClip
    linarith only [hClip, hSo, hTailRaw]
  refine ⟨hAtom.1, ?_, ?_, ?_⟩
  · rw [← hNorm, ← sub_div]
    exact (div_le_div_iff_of_pos_right hRpow).2 hLeft
  · exact (div_le_div_iff_of_pos_right hRpow).2 (neg_le_neg (Real.log_le_log hAtom.1 hCher.2.1))
  · rw [← hNorm, ← add_div]
    exact (div_le_div_iff_of_pos_right hRpow).2 (by linarith only [hRaw])

end C181Broader
