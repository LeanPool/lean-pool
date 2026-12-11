/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofWeakBM
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
import Mathlib.Tactic.Positivity

/-! # Actual Roof Homothety Converse -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

/-- Strictness for the exact product-space limiting hard roofs, with arbitrary
positive volumes and no chosen ratio or equal-mass hypothesis. -/
theorem actual_roof_positive_homothety_of_equal_BM {d : ℕ} (K L W : Set ((Fin d → ℝ) × ℝ))
    (kc : IsCompact K) (lc : IsCompact L) (wc : IsCompact W) (kv : Convex ℝ K) (lv : Convex ℝ L)
    (kp : 0 < volume.real K) (lp : 0 < volume.real L) (wp : 0 < volume.real W)
    (inc : K + L ⊆ W) (eq : (volume.real K) ^ ((d : ℝ) + 1)⁻¹ + (volume.real L) ^ ((d : ℝ) + 1)⁻¹ =
      (volume.real W) ^ ((d : ℝ) + 1)⁻¹) :
    ∃ (b : ℝ) (v : (Fin d→ℝ)×ℝ), 0<b ∧ L = (fun x => b • x + v) '' K := by
  let e := roofEuclideanCoordinates d
  let A := e ⁻¹' K
  let B := e ⁻¹' L
  have compactA : IsCompact A := e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr kc
  have compactB : IsCompact B := e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr lc
  have volumeA : volume A = volume K := roofEuclideanCoordinates_volume_preimage K
  have volumeB : volume B = volume L := roofEuclideanCoordinates_volume_preimage L
  have positiveA : volume A ≠ 0 := by
    rw [volumeA]
    exact ENNReal.toReal_ne_zero.mp kp.ne' |>.1
  have positiveB : volume B ≠ 0 := by
    rw [volumeB]
    exact ENNReal.toReal_ne_zero.mp lp.ne' |>.1
  have volumeSum : volume (A + B) = volume (K + L) := by
    dsimp only [A, B, e]
    rw [roofEuclideanCoordinates_preimage_add, roofEuclideanCoordinates_volume_preimage]
  have dimension : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have exponentPositive : 0 < ((d : ℝ) + 1)⁻¹ := by positivity
  have reverseBound : volume.real (K + L) ^ ((d : ℝ) + 1)⁻¹ ≤
      (volume.real K) ^ ((d : ℝ) + 1)⁻¹ + (volume.real L) ^ ((d : ℝ) + 1)⁻¹ := by
    rw [eq, Real.rpow_le_rpow_iff measureReal_nonneg wp.le exponentPositive]
    exact measureReal_mono inc wc.measure_ne_top
  obtain ⟨v, b, hb, hB⟩ := Convex.exists_eq_vadd_smul_of_volume_real_rpow_le
    (kv.linear_preimage e.toLinearMap) compactA positiveA
    (lv.linear_preimage e.toLinearMap) compactB positiveB
    (c := 1) (d := 1) zero_lt_one zero_lt_one (by
      rw [dimension, Nat.cast_add, Nat.cast_one, one_smul, one_smul, one_mul, one_mul]
      change (volume (A + B)).toReal ^ ((d : ℝ) + 1)⁻¹ ≤
        (volume A).toReal ^ ((d : ℝ) + 1)⁻¹ + (volume B).toReal ^ ((d : ℝ) + 1)⁻¹
      rw [volumeSum, volumeA, volumeB]
      exact reverseBound)
  refine ⟨b, e v, hb, ?_⟩
  have transport := congrArg (fun S : Set (EuclideanSpace ℝ (Fin (d + 1))) ↦ e '' S) hB
  change e '' (e ⁻¹' L) = e '' (v +ᵥ b • (e ⁻¹' K)) at transport
  rw [image_preimage_eq _ e.surjective, ← image_vadd, ← image_smul, image_image, image_image]
    at transport
  rw [← image_preimage_eq K e.surjective, image_image]
  simpa only [Function.comp_def, vadd_eq_add, map_add, map_smul, add_comm] using transport

end C181Broader
