/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofWeakBM
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety

/-! # Actual Roof Homothety Converse -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

/-- Strictness for the exact product-space limiting hard roofs, with arbitrary
positive volumes and no chosen ratio or equal-mass hypothesis. This is the product-coordinate
form of Tau Ceti's additive Brunn–Minkowski equality theorem. -/
theorem actual_roof_positive_homothety_of_equal_BM {d : ℕ} (K L W : Set ((Fin d → ℝ) × ℝ))
    (kc : IsCompact K) (lc : IsCompact L) (wc : IsCompact W) (kv : Convex ℝ K) (lv : Convex ℝ L)
    (kp : 0 < volume.real K) (lp : 0 < volume.real L) (wp : 0 < volume.real W)
    (inc : K + L ⊆ W) (eq : (volume.real K) ^ ((d : ℝ) + 1)⁻¹ + (volume.real L) ^ ((d : ℝ) + 1)⁻¹ =
      (volume.real W) ^ ((d : ℝ) + 1)⁻¹) :
    ∃ (b : ℝ) (v : (Fin d→ℝ)×ℝ), 0<b ∧ L = (fun x => b • x + v) '' K := by
  let e := roofEuclideanCoordinates d
  let A := e ⁻¹' K
  let B := e ⁻¹' L
  let C := e ⁻¹' W
  have mp := roofEuclideanCoordinates_measurePreserving d
  have volume_preimage (S : Set ((Fin d → ℝ) × ℝ)) : volume (e ⁻¹' S) = volume S :=
    mp.measure_preimage_emb e.toHomeomorph.measurableEmbedding S
  have volume_real_preimage (S : Set ((Fin d → ℝ) × ℝ)) :
      volume.real (e ⁻¹' S) = volume.real S := congrArg ENNReal.toReal (volume_preimage S)
  have sum_subset : A + B ⊆ C := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact show e (x + y) ∈ W by rw [map_add]; exact inc (add_mem_add hx hy)
  have compact (S : Set ((Fin d → ℝ) × ℝ)) (hS : IsCompact S) : IsCompact (e ⁻¹' S) :=
    e.toHomeomorph.isCompact_preimage.mpr hS
  have positive_volume (S : Set ((Fin d → ℝ) × ℝ)) (hS : 0 < volume.real S) :
      volume (e ⁻¹' S) ≠ 0 := by
    rw [volume_preimage]
    exact fun h => hS.ne' (by simp [Measure.real, h])
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have sum_nonneg : 0 ≤ volume.real (A + B) := ENNReal.toReal_nonneg
  have reverse_bound :
      volume.real ((1 : ℝ) • A + (1 : ℝ) • B) ^ ((d : ℝ) + 1)⁻¹ ≤
        1 * volume.real A ^ ((d : ℝ) + 1)⁻¹ + 1 * volume.real B ^ ((d : ℝ) + 1)⁻¹ := by
    rw [one_smul, one_smul, one_mul, one_mul, volume_real_preimage, volume_real_preimage, eq,
      Real.rpow_le_rpow_iff sum_nonneg wp.le (by positivity), ← volume_real_preimage W]
    exact measureReal_mono sum_subset (compact W wc).measure_ne_top
  have convex_A : Convex ℝ A := kv.linear_preimage e.toLinearMap
  have convex_B : Convex ℝ B := lv.linear_preimage e.toLinearMap
  obtain ⟨v, b, hb, hB⟩ := convex_A.exists_eq_vadd_smul_of_volume_real_rpow_le
    (compact K kc) (positive_volume K kp) convex_B
    (compact L lc) (positive_volume L lp) zero_lt_one zero_lt_one
    (by simpa only [dim, Nat.cast_add, Nat.cast_one] using reverse_bound)
  refine ⟨b, e v, hb, ?_⟩
  have image_B : L = e '' B := (Set.image_preimage_eq L e.surjective).symm
  have image_K : A = e.symm '' K := (e.toEquiv.image_symm_eq_preimage K).symm
  rw [image_B, hB, ← Set.image_vadd, ← Set.image_smul, image_K,
    Set.image_image, Set.image_image, Set.image_image]
  congr 1
  funext x
  simp only [vadd_eq_add, map_add, map_smul, e.apply_symm_apply, add_comm]

end C181Broader
