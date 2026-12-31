/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.CoareaFlat
public import LeanPool.OpaqueSets.ConeCoordinates
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The coarea factor of a flat graph is the length of its unit normal's
projection onto the two-dimensional slicing direction. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace

theorem joinHeight_inner {k : ℕ} (x y : Space k) (s t : ℝ) :
    ⟪joinHeight x s, joinHeight y t⟫_ℝ = ⟪x, y⟫_ℝ + s * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [joinHeight_first, joinHeight_last, Real.inner_apply]

theorem joinHeight_norm_sq {k : ℕ} (x : Space k) (t : ℝ) :
    ‖joinHeight x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, ← sq] using joinHeight_inner x x t t

theorem reconstruct_height {k : ℕ} (x : Space (k + 1)) :
    joinHeight (horizontalPart x) (x (Fin.last k)) = x := by
  ext i
  exact Fin.lastCases (joinHeight_last _ _) (fun j => joinHeight_first _ _ j) i

/-- An orthonormal chart for a product of an offset and a scalar. -/
noncomputable def sheetCoordinates (m : ℕ) : SheetParameter m ≃ₗᵢ[ℝ] Space (m + 1) where
  toFun x := joinHeight x.fst x.snd
  invFun x := WithLp.toLp 2 (horizontalPart x, x (Fin.last m))
  left_inv x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (horizontalPart_join _ _) (joinHeight_last _ _)
  right_inv x := by
    change joinHeight (horizontalPart x) (x (Fin.last m)) = x
    exact reconstruct_height x
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖joinHeight x.fst x.snd‖ ^ 2 = ‖x‖ ^ 2
    rw [joinHeight_norm_sq, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- Linear parametrization of a graph with the given gradient. -/
noncomputable def slopeGraph {k : ℕ} (v : Space k) : Space k →ₗ[ℝ] Space (k + 1) where
  toFun x := joinHeight x ⟪v, x⟫_ℝ
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [inner_add_right]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [real_inner_smul_right, smul_eq_mul]

theorem slopeGraph_jacobian_sq {k : ℕ} (v : Space k) :
    (slopeGraph v).normDet ^ 2 = 1 + ‖v‖ ^ 2 := by
  classical
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have hGram : Matrix.gram ℝ (fun i => slopeGraph v (b i)) =
      1 + Matrix.replicateCol Unit (fun i => v i) * Matrix.replicateRow Unit (fun i => v i) := by
    ext i j
    rw [Matrix.gram_apply]
    change ⟪joinHeight (b i) ⟪v, b i⟫_ℝ, joinHeight (b j) ⟪v, b j⟫_ℝ⟫_ℝ = _
    rw [joinHeight_inner, orthonormal_iff_ite.mp b.orthonormal i j]
    simp [b, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply,
      EuclideanSpace.inner_single_right]
  have h : (slopeGraph v).normDet ^ 2 = (Matrix.gram ℝ (fun i => slopeGraph v (b i))).det :=
    (slopeGraph v).normDet_sq_eq_det_gram b
  rw [h, hGram, Matrix.det_one_add_replicateCol_mul_replicateRow, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Linear part of the graph at offset zero in Fubini coordinates. -/
noncomputable def faceMap {m : ℕ} (v : Space (m + 1)) (d : ℝ) :
    SheetParameter m →ᵃ[ℝ] Space (m + 2) :=
  (AffineEquiv.vaddConst ℝ (joinHeight (0 : Space (m + 1)) d)).toAffineMap.comp
    (((slopeGraph v).comp (sheetCoordinates m).toLinearEquiv.toLinearMap).toAffineMap)

private theorem faceMap_apply {m : ℕ} (v : Space (m + 1)) (d : ℝ) (y : Space m) (t : ℝ) :
    faceMap v d (WithLp.toLp 2 (y, t)) =
      joinHeight (joinHeight y t) (d + ⟪v, joinHeight y t⟫_ℝ) := by
  change joinHeight (joinHeight y t) ⟪v, joinHeight y t⟫_ℝ +
    joinHeight (0 : Space (m + 1)) d = _
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [add_comm]

private theorem faceMap_jacobian {m : ℕ} (v : Space (m + 1)) (d : ℝ) :
    (faceMap v d).linear.normDet = Real.sqrt (1 + ‖v‖ ^ 2) := by
  change ((slopeGraph v).comp (sheetCoordinates m).toLinearEquiv.toLinearMap).normDet = _
  have hd : (sheetCoordinates m).toLinearEquiv.toLinearMap.normDet = 1 :=
    (sheetCoordinates m).toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ (sheetCoordinates m).toLinearEquiv.finrank_eq,
    hd, mul_one, ← slopeGraph_jacobian_sq,
    Real.sqrt_sq (slopeGraph v).normDet_nonneg]

private theorem faceMap_fiber_jacobian {m : ℕ} (v : Space (m + 1)) (d : ℝ) :
    ((faceMap v d).comp (sheetFiber (0 : Space m))).linear.normDet =
      Real.sqrt (1 + (v (Fin.last m)) ^ 2) := by
  let L := ((faceMap v d).comp (sheetFiber (0 : Space m))).linear
  have h1 : L 1 = joinHeight (joinHeight (0 : Space m) 1) (v (Fin.last m)) := by
    change slopeGraph v (joinHeight (0 : Space m) 1) = _
    change joinHeight _ ⟪v, joinHeight (0 : Space m) 1⟫_ℝ = _
    congr 1
    calc
      _ = ⟪joinHeight (horizontalPart v) (v (Fin.last m)), joinHeight (0 : Space m) 1⟫_ℝ := by
        rw [reconstruct_height]
      _ = _ := by simp [joinHeight_inner]
  have hg := L.normDet_sq_eq_det_gram (OrthonormalBasis.singleton Unit ℝ)
  have hsq : L.normDet ^ 2 = 1 + (v (Fin.last m)) ^ 2 := by
    simpa [Matrix.det_unique, Matrix.gram_apply, OrthonormalBasis.singleton_apply,
      h1, real_inner_self_eq_norm_sq, joinHeight_norm_sq] using hg
  change L.normDet = _
  rw [← hsq, Real.sqrt_sq L.normDet_nonneg]

/-- Offset coordinates forget the final two coordinates. -/
noncomputable def faceOffset (m : ℕ) : Space (m + 2) →ₗ[ℝ] Space m where
  toFun x := horizontalPart (horizontalPart x)
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

/-- For every measurable part of a hyperplane given as a graph, the coarea
factor is the Euclidean projected-normal length. Both Jacobians are computed;
no chart determinant occurs in the result. -/
theorem affine_graph_section_data {m : ℕ} (v : Space (m + 1)) (d : ℝ)
    (F : Set (Space (m + 2))) (hF : MeasurableSet F)
    (hgraph : ∀ z ∈ F, z (Fin.last (m + 1)) = d + ⟪v, horizontalPart z⟫_ℝ) :
    AEMeasurable (fun y : Space m => hmeasure 1 (F ∩ ((faceOffset m) ⁻¹' {y}))) volume ∧
    (∫⁻ y : Space m, hmeasure 1 (F ∩ ((faceOffset m) ⁻¹' {y}))) =
      ENNReal.ofReal (Real.sqrt (1 + (v (Fin.last m)) ^ 2) / Real.sqrt (1 + ‖v‖ ^ 2)) *
        hmeasure (m + 1) F := by
  let A := faceMap v d
  let D := (fun yt : Space m × ℝ => A (WithLp.toLp 2 yt)) ⁻¹' F
  have hD : MeasurableSet D := hF.preimage (A.continuous_of_finiteDimensional.measurable.comp
    (WithLp.volume_preserving_toLp (Space m) ℝ).measurable)
  have hπ (y : Space m) (t : ℝ) : (faceOffset m) (A (WithLp.toLp 2 (y, t))) = y := by
    change horizontalPart (horizontalPart (faceMap v d _)) = y
    rw [faceMap_apply, horizontalPart_join, horizontalPart_join]
  have heq : sheetPatch A D = F := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      let x := horizontalPart z
      let p := WithLp.toLp 2 (horizontalPart x, x (Fin.last m))
      have hAz : A p = z := by
        change faceMap v d (WithLp.toLp 2 (_, _)) = z
        rw [faceMap_apply, reconstruct_height, ← hgraph z hz, reconstruct_height]
      exact ⟨p, show A p ∈ F by rwa [hAz], hAz⟩
  constructor
  · change AEMeasurable (fun y : Space m =>
      hmeasure 1 (F ∩ (faceOffset m).toAffineMap ⁻¹' {y})) volume
    simp only [← heq, sheetPatch_fiber_measure A (faceOffset m).toAffineMap hπ D]
    exact (measurable_const.mul (measurable_measure_prodMk_left (ν := volume) hD)).aemeasurable
  have h := affineSheet_coarea A (faceOffset m).toAffineMap hπ D hD.nullMeasurableSet
  rw [heq, faceMap_jacobian, faceMap_fiber_jacobian] at h
  change ENNReal.ofReal (Real.sqrt (1 + ‖v‖ ^ 2)) *
      (∫⁻ y : Space m, hmeasure 1 (F ∩ ((faceOffset m) ⁻¹' {y}))) = _ at h
  have hp : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := by positivity
  have hpos := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal (Real.sqrt (1 + ‖v‖ ^ 2)))⁻¹ *
        (ENNReal.ofReal (Real.sqrt (1 + ‖v‖ ^ 2)) *
          (∫⁻ y : Space m, hmeasure 1 (F ∩ ((faceOffset m) ⁻¹' {y})))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h]; ac_rfl

theorem affine_graph_section_integral {m : ℕ} (v : Space (m + 1)) (d : ℝ)
    (F : Set (Space (m + 2))) (hF : MeasurableSet F)
    (hgraph : ∀ z ∈ F, z (Fin.last (m + 1)) = d + ⟪v, horizontalPart z⟫_ℝ) :
    (∫⁻ y : Space m, hmeasure 1 (F ∩ ((faceOffset m) ⁻¹' {y}))) =
      ENNReal.ofReal (Real.sqrt (1 + (v (Fin.last m)) ^ 2) / Real.sqrt (1 + ‖v‖ ^ 2)) *
        hmeasure (m + 1) F :=
  (affine_graph_section_data v d F hF hgraph).2

end OpaqueSets
