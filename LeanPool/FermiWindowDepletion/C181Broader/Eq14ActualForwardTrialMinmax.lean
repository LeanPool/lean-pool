/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualForwardDirectSumEnergy
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalBandTrialCapture
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualLeftGramMinmax
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Forward Trial Minmax -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace C181Broader

/-- The original band trial is exactly the original physical direct sum,
then the unitary Fourier transform, then restriction to the actual cycle
band. Its native support means no energy is lost in this restriction. -/
@[expose] def eq14ActualForwardBandTrial {d : ℕ} (F : Set (PhysicalSpace d))
    (b R h q L : ℝ) (J K : Finset (Fin d → ℤ)) :
    (J → K → ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (eq10CycleBand F)) :=
  (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 (eq10CycleBand F)).toLinearMap.comp
    ((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).toLinearEquiv.toLinearMap.comp
      (eq14ActualForwardDirectSum b R h q L J K))

/-- The genuine trial injects its entire cell×mode dimension into the
count of original left eigenindex deficiencies at most δ. The comparison
is in the original Haar operator, not a trial-space surrogate. -/
theorem eq14_actual_forward_trial_minmax {d : ℕ} {I : Type*}
    {b R h qi qm qo pad δ : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) (hh : 0 < h) (hi : 0 < qi)
    (him : qi < qm) (hmo : qm < qo) (hw : qm * h < 2 * (qi * h))
    (Fminus F A : Set (PhysicalSpace d)) (hF : MeasurableSet F) (hA : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (J K : Finset (Fin d → ℤ))
    (hDA : ∀ i : J, eq14ConcentricPhysicalSubcube h i.val qo ⊆ A)
    (hDD : ∀ i j : J, i ≠ j → Disjoint (eq14ConcentricPhysicalSubcube h i.val qo)
      (eq14ConcentricPhysicalSubcube h j.val qo))
    (hPadB : 2 * Real.pi * b ≤ pad)
    (hBand : ∀ j ∈ K, (2 * Real.pi) • forwardCycleMode (qi * h)⁻¹ j ∈ Fminus)
    (hPad : ∀ u ∈ Fminus, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ pad) → u + v ∈ F)
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hIn : ENNReal.ofReal α ≤ ∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((qm-qi) * h / 4),
      ENNReal.ofReal (eq14RealRadiusSincTensor b R y))
    (hOut : (2 : ℝ≥0∞)^d * (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((qo-qm) * h / 4))ᶜ,
      ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) ≤ ENNReal.ofReal ε)
    (hStrong : 0 < α - Real.sqrt ((J.card : ℝ) * ε))
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hRel : (J.card : ℝ) * ε ≤ δ * (α - Real.sqrt ((J.card : ℝ) * ε))^2)
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict A))) (ell : I → ℝ)
    (he : let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
            (volume.restrict A)
          ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    ∃ B : Finset I, B.card = J.card * K.card ∧ ∀ i ∈ B, 1 - ell i ≤ δ := by
  let U := eq14ActualForwardDirectSum b R h qm (qi * h) J K
  let T := eq14ActualForwardBandTrial F b R h qm (qi * h) J K
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict A)
  let κ := α - Real.sqrt ((J.card : ℝ) * ε)
  let S := eq14NativeCoefficientEnergy J K
  have cap (a : J → K → ℂ) : ‖T a‖^2 = ‖U a‖^2 ∧
      ‖T a‖^2 - ‖G (T a)‖^2 = ‖eq14PhysicalCut Aᶜ hA.compl (U a)‖^2 := by
    let Φ := Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ
    have hSupp := eq14_actual_forward_direct_sum_support (b:=b) (R:=R) (h:=h)
      (q:=qm) (L:=qi * h) J K a Fminus F hPadB hBand hPad
    have hhC := eq14_actual_physical_band_trial_capture F A hF hA (Φ (U a)) hSupp
    have heq : Φ.symm (Φ (U a)) = U a := Φ.symm_apply_apply _
    change ‖T a‖^2 = ‖Φ.symm (Φ (U a))‖^2 ∧
      ‖T a‖^2 - ‖G (T a)‖^2 = ‖eq14PhysicalCut Aᶜ hA.compl (Φ.symm (Φ (U a)))‖^2 at hhC
    rw [heq] at hhC
    exact hhC
  have est (a : J → K → ℂ) : κ^2 * S a ≤ ‖T a‖^2 ∧
      ‖T a‖^2 - ‖G (T a)‖^2 ≤ ((J.card : ℝ) * ε) * S a := by
    have h := eq14_actual_forward_direct_sum_energy hb hR hh hi him hmo hw
      A hA J K a hDA hDD hα hε hIn hOut
    have hh' : κ * Real.sqrt (S a) ≤ ‖U a‖ := h.1
    have hN := pow_le_pow_left₀ (mul_nonneg hStrong.le (Real.sqrt_nonneg _)) hh' 2
    rw [mul_pow, Real.sq_sqrt (eq14_native_coefficient_energy_nonneg J K a)] at hN
    exact ⟨hN.trans_eq (cap a).1.symm, (cap a).2.trans_le h.2⟩
  have hT : Function.Injective T := by
    intro a a' heq
    apply sub_eq_zero.mp
    by_contra hn
    have hP := eq14_native_coefficient_energy_pos J K hn
    have hP' : 0 < κ^2 * S (a-a') := mul_pos (sq_pos_of_pos hStrong) hP
    have hZ : T (a-a') = 0 := by rw [map_sub, heq, sub_self]
    have hE := (est (a-a')).1
    rw [hZ, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hE
    exact (not_lt_of_ge hE) hP'
  have hDef (a : J → K → ℂ) : ‖T a‖^2 - ‖G (T a)‖^2 ≤ δ*‖T a‖^2 := by
    have hS : 0 ≤ S a := eq14_native_coefficient_energy_nonneg J K a
    calc
      _ ≤ ((J.card : ℝ) * ε) * S a := (est a).2
      _ ≤ (δ * κ^2) * S a := mul_le_mul_of_nonneg_right hRel hS
      _ = δ * (κ^2 * S a) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (est a).1 hδ
  obtain ⟨B, hB, hbe⟩ := eq14_right_trial_to_left_gram_count G u ell he T hT hδ₁ hDef
  exact ⟨B, hB.trans (eq14_actual_forward_direct_sum_finrank J K), hbe⟩

end C181Broader
