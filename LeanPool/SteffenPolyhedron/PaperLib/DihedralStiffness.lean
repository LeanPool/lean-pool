/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TetrahedronCayleyMenger/DihedralStiffness.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.TetrahedronCayleyMengerBasic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Barycentric Gradients, Dihedral Angles, Wirth–Dreiding, and Tetrahedral Cotangents

Barycentric gradients `Affine.Simplex.barycentricGrad`, barycentric affine functionals, interior
dihedral angles `Affine.Simplex.dihedralAngle`, the general `n`-dimensional stiffness inner-product
formula, the planar triangle cotangent formula, the Cayley–Menger cofactor–gradient identity,
Wirth–Dreiding's dihedral-cosine formula, the tetrahedral volume-sine and cotangent stiffness
formulas, and `EuclideanSpace ℝ (Fin 3)` nonobtuse and obtuse tetrahedron witnesses.

## Main declarations

- `Affine.Simplex.barycentricGrad`, `Affine.Simplex.barycentricAffine`,
  `Affine.Simplex.dihedralAngle`, `Affine.Simplex.volume_mul_inner_barycentricGrad`,
  `Affine.Simplex.triangle_dihedralAngle_eq_angle`,
  `Affine.Simplex.triangle_volume_mul_inner_barycentricGrad`.
- `Affine.Simplex.cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner`,
  `Affine.Simplex.cos_dihedralAngle_eq_cayleyMengerCofactor_div`,
  `Affine.Simplex.tetrahedron_volume_eq_mul_sin_dihedralAngle`,
  `Affine.Simplex.tetrahedron_volume_mul_inner_barycentricGrad`,
  `Affine.Simplex.tetrahedron_setIntegral_inner_barycentricGrad`.
- `Affine.Simplex.stdEuclideanSimplex_three_volume`,
  `Affine.Simplex.stdEuclideanSimplex_three_cayleyMengerDet`,
  `Affine.Simplex.stdEuclideanSimplex_three_dihedralAngle_le_pi_div_two`,
  `Affine.Simplex.obtuseTetrahedron`, `Affine.Simplex.exists_nonobtuse_tetrahedron`,
  `Affine.Simplex.exists_obtuse_dihedralAngle_tetrahedron`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Affine.Simplex

/-! ### 3. Barycentric gradients, affine basis functionals, and dihedral angles -/

section BarycentricGradAndDihedral

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- The `i`-th barycentric gradient vector `∇λ_i = h_i⁻² (p_i -ᵥ f_i)` of a nondegenerate
`n`-simplex `s` (`n ≥ 1`), pointing orthogonally from the facet opposite vertex `i` toward vertex
`i` with norm `h_i⁻¹`. -/
noncomputable def barycentricGrad {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : V :=
  (s.height i ^ 2)⁻¹ • (s.points i -ᵥ s.altitudeFoot i)

/-- Definitional unfolding of `Affine.Simplex.barycentricGrad`. -/
theorem barycentricGrad_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.barycentricGrad i = (s.height i ^ 2)⁻¹ • (s.points i -ᵥ s.altitudeFoot i) := rfl

/-- Every barycentric gradient vector of a simplex is nonzero. -/
theorem barycentricGrad_ne_zero {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : s.barycentricGrad i ≠ 0 := by
  rw [barycentricGrad_def]
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (s.height_pos i).ne'))
    (vsub_ne_zero.mpr (s.ne_altitudeFoot i))

/-- The norm of the `i`-th barycentric gradient is the reciprocal of the `i`-th altitude height. -/
theorem norm_barycentricGrad {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    ‖s.barycentricGrad i‖ = (s.height i)⁻¹ := by
  rw [barycentricGrad_def, norm_smul, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm_vsub V, ← Affine.Simplex.height]
  have hh : s.height i ≠ 0 := (s.height_pos i).ne'
  field_simp

/-- The norm of the `i`-th barycentric gradient equals `|F_i| / (n * |s|)`. -/
theorem norm_barycentricGrad_eq_faceOpposite_volume_div {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    ‖s.barycentricGrad i‖ = (s.faceOpposite i).volume / ((n : ℝ) * s.volume) := by
  rw [norm_barycentricGrad]
  have hvol := s.volume_eq i
  have hh : s.height i ≠ 0 := (s.height_pos i).ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsv : s.volume ≠ 0 := s.volume_pos.ne'
  rw [hvol]
  field_simp

/-- Inner product of `s.barycentricGrad i` with the displacement from `s.altitudeFoot i` to
vertex `s.points j` is the Kronecker delta `δ_{ij}`. -/
@[simp]
theorem inner_barycentricGrad_vsub_altitudeFoot {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    ⟪s.barycentricGrad i, s.points j -ᵥ s.altitudeFoot i⟫ = if j = i then 1 else 0 := by
  rw [barycentricGrad_def, real_inner_smul_left]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
      ← dist_eq_norm_vsub V, ← Affine.Simplex.height]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (s.height_pos j).ne')
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
    have horth : s.points i -ᵥ s.altitudeFoot i ∈
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ :=
      EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
    have hj_mem : s.points j ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
      refine subset_affineSpan ℝ _ ?_
      rw [Affine.Simplex.range_faceOpposite_points]
      exact ⟨j, by simp [hji], rfl⟩
    have hv_mem : s.points j -ᵥ s.altitudeFoot i ∈
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction :=
      AffineSubspace.vsub_mem_direction hj_mem (s.altitudeFoot_mem_affineSpan_faceOpposite i)
    rw [Submodule.inner_left_of_mem_orthogonal hv_mem horth, mul_zero]

/-- Inner product of `s.barycentricGrad i` with an edge vector `s.points j -ᵥ s.points k` is
`δ_{ij} - δ_{ik}`. -/
@[simp]
theorem inner_barycentricGrad_vsub_points {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j k : Fin (n + 1)) :
    ⟪s.barycentricGrad i, s.points j -ᵥ s.points k⟫ =
      (if j = i then 1 else 0) - (if k = i then 1 else 0) := by
  have hsub : s.points j -ᵥ s.points k =
      (s.points j -ᵥ s.altitudeFoot i) - (s.points k -ᵥ s.altitudeFoot i) := by
    simp
  rw [hsub, inner_sub_right, inner_barycentricGrad_vsub_altitudeFoot,
    inner_barycentricGrad_vsub_altitudeFoot]

/-- Every barycentric gradient lies in the vector span of the simplex. -/
theorem barycentricGrad_mem_vectorSpan {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) :
    s.barycentricGrad i ∈ vectorSpan ℝ (Set.range s.points) := by
  rw [barycentricGrad_def]
  refine Submodule.smul_mem _ _ ?_
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ ⟨i, rfl⟩) (s.altitudeFoot_mem_affineSpan i)

/-- **Uniqueness characterization of barycentric gradients.** A vector `v` in
`vectorSpan ℝ (Set.range s.points)` whose inner products with all edge differences
`s.points j -ᵥ s.points k` equal `δ_{ij} - δ_{ik}` must equal `s.barycentricGrad i`. -/
theorem barycentricGrad_eq_of_inner_vsub {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) {v : V} (hv_mem : v ∈ vectorSpan ℝ (Set.range s.points))
    (hv_inner : ∀ j k : Fin (n + 1),
      ⟪v, s.points j -ᵥ s.points k⟫ = (if j = i then 1 else 0) - (if k = i then 1 else 0)) :
    v = s.barycentricGrad i := by
  have hdiff_mem : v - s.barycentricGrad i ∈ vectorSpan ℝ (Set.range s.points) :=
    Submodule.sub_mem _ hv_mem (s.barycentricGrad_mem_vectorSpan i)
  have horth : ∀ w ∈ vectorSpan ℝ (Set.range s.points), ⟪v - s.barycentricGrad i, w⟫ = 0 := by
    intro w hw
    rw [← span_edgeVecs_eq_vectorSpan s] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [inner_sub_left, hv_inner, inner_barycentricGrad_vsub_points, sub_self]
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      rw [real_inner_smul_right, hx, mul_zero]
  have hself : ⟪v - s.barycentricGrad i, v - s.barycentricGrad i⟫ = 0 :=
    horth _ hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- The barycentric gradients of any simplex sum to zero. -/
@[simp]
theorem sum_barycentricGrad {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) :
    ∑ i : Fin (n + 1), s.barycentricGrad i = 0 := by
  have hmem : ∑ i : Fin (n + 1), s.barycentricGrad i ∈ vectorSpan ℝ (Set.range s.points) :=
    Submodule.sum_mem _ fun i _ ↦ s.barycentricGrad_mem_vectorSpan i
  have horth : ∀ w ∈ vectorSpan ℝ (Set.range s.points),
      ⟪∑ i : Fin (n + 1), s.barycentricGrad i, w⟫ = 0 := by
    intro w hw
    rw [← span_edgeVecs_eq_vectorSpan s] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [sum_inner]
      simp [inner_barycentricGrad_vsub_points]
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      rw [real_inner_smul_right, hx, mul_zero]
  exact inner_self_eq_zero.mp (horth _ hmem)

/-- Reindexing vertices permutes barycentric gradients by `e.symm`. -/
@[simp]
theorem barycentricGrad_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    (s.reindex e).barycentricGrad i = s.barycentricGrad (e.symm i) := by
  simp [barycentricGrad_def]

/-- Affine isometries push forward barycentric gradients via their linear isometry part. -/
@[simp]
theorem barycentricGrad_map {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂)
    (i : Fin (n + 1)) :
    (s.map f.toAffineMap f.injective).barycentricGrad i =
      f.linearIsometry (s.barycentricGrad i) := by
  rw [barycentricGrad_def, barycentricGrad_def, Affine.Simplex.height_map,
    Affine.Simplex.altitudeFoot_map, Affine.Simplex.map_points]
  simp only [AffineIsometry.coe_toAffineMap, map_smul, AffineIsometry.map_vsub,
    Function.comp_apply]

/-- The `i`-th barycentric affine functional `φ_i(x) = ⟪∇λ_i, x -ᵥ f_i⟫` of an `n`-simplex `s`,
taking value `1` at `s.points i` and `0` at every other vertex. -/
noncomputable def barycentricAffine {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) : P →ᵃ[ℝ] ℝ where
  toFun x := ⟪s.barycentricGrad i, x -ᵥ s.altitudeFoot i⟫
  linear := (innerSL ℝ (s.barycentricGrad i)).toLinearMap
  map_vadd' p v := by
    simp [vadd_vsub_assoc, inner_add_right]

/-- Definitional unfolding of `Affine.Simplex.barycentricAffine`. -/
theorem barycentricAffine_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    (s.barycentricAffine i : P → ℝ) = fun x ↦ ⟪s.barycentricGrad i, x -ᵥ s.altitudeFoot i⟫ :=
  rfl

/-- Pointwise evaluation formula for `Affine.Simplex.barycentricAffine`. -/
@[grind =]
theorem barycentricAffine_apply {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i : Fin (n + 1)) (x : P) :
    s.barycentricAffine i x = ⟪s.barycentricGrad i, x -ᵥ s.altitudeFoot i⟫ := rfl

/-- The `i`-th barycentric affine functional satisfies the Kronecker property at the vertices. -/
@[simp, grind =]
theorem barycentricAffine_points {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.barycentricAffine i (s.points j) = if j = i then 1 else 0 :=
  s.inner_barycentricGrad_vsub_altitudeFoot i j

/-- The barycentric affine functionals form a partition of unity on all of `P`. -/
@[simp]
theorem sum_barycentricAffine {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (x : P) :
    ∑ i : Fin (n + 1), s.barycentricAffine i x = 1 := by
  have hsplit (i : Fin (n + 1)) :
      s.barycentricAffine i x =
        ⟪s.barycentricGrad i, x -ᵥ s.points 0⟫ +
          ⟪s.barycentricGrad i, s.points 0 -ᵥ s.altitudeFoot i⟫ := by
    rw [barycentricAffine_apply, ← inner_add_right, vsub_add_vsub_cancel]
  simp_rw [hsplit, Finset.sum_add_distrib, ← sum_inner, sum_barycentricGrad, inner_zero_left,
    zero_add, inner_barycentricGrad_vsub_altitudeFoot]
  simp

/-- In an inner product space `V`, `s.barycentricAffine i` has constant Fréchet derivative
`innerSL ℝ (s.barycentricGrad i)` everywhere. -/
theorem hasFDerivAt_barycentricAffine {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ V n)
    (i : Fin (n + 1)) (x : V) :
    HasFDerivAt (s.barycentricAffine i) (innerSL ℝ (s.barycentricGrad i)) x := by
  have hfun : (s.barycentricAffine i : V → ℝ) =
      fun y ↦ innerSL ℝ (s.barycentricGrad i) y -
        innerSL ℝ (s.barycentricGrad i) (s.altitudeFoot i) := by
    ext y
    simp [barycentricAffine_apply, vsub_eq_sub, inner_sub_right]
  rw [hfun]
  simpa using (innerSL ℝ (s.barycentricGrad i)).hasFDerivAt.sub_const
    (innerSL ℝ (s.barycentricGrad i) (s.altitudeFoot i))

/-- The Fréchet derivative of `s.barycentricAffine i` at any `x ∈ V` is
`innerSL ℝ (s.barycentricGrad i)`. -/
@[simp]
theorem fderiv_barycentricAffine {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ V n)
    (i : Fin (n + 1)) (x : V) :
    fderiv ℝ (s.barycentricAffine i) x = innerSL ℝ (s.barycentricGrad i) :=
  (s.hasFDerivAt_barycentricAffine i x).fderiv

/-- On `EuclideanSpace ℝ (Fin n)`, integrating the constant inner product of barycentric
gradients over `s.closedInterior` gives `s.volume * ⟪s.barycentricGrad i, s.barycentricGrad j⟫`. -/
theorem setIntegral_inner_barycentricGrad {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (i j : Fin (n + 1)) :
    ∫ _ in s.closedInterior, ⟪s.barycentricGrad i, s.barycentricGrad j⟫ =
      s.volume * ⟪s.barycentricGrad i, s.barycentricGrad j⟫ := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul,
    ← Affine.Simplex.volume_eq_volume_real_closedInterior (finrank_euclideanSpace_fin (n := n))]

/-- The interior dihedral angle `α_{kl}` between facets `F_k` and `F_l` of an `n`-simplex `s`,
defined as the angle between the inward normal `s.barycentricGrad k` and the outward normal
`-s.barycentricGrad l`. -/
noncomputable def dihedralAngle {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (k l : Fin (n + 1)) : ℝ :=
  InnerProductGeometry.angle (s.barycentricGrad k) (-s.barycentricGrad l)

/-- Definitional unfolding of `Affine.Simplex.dihedralAngle`. -/
theorem dihedralAngle_def {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    s.dihedralAngle k l =
      InnerProductGeometry.angle (s.barycentricGrad k) (-s.barycentricGrad l) := rfl

/-- The dihedral angle is symmetric in its two facet indices. -/
theorem dihedralAngle_comm {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    s.dihedralAngle k l = s.dihedralAngle l k := by
  rw [dihedralAngle_def, dihedralAngle_def, InnerProductGeometry.angle_comm,
    InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right]

/-- The dihedral angle of a facet with itself is `π`. -/
@[simp]
theorem dihedralAngle_self {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k : Fin (n + 1)) :
    s.dihedralAngle k k = Real.pi := by
  rw [dihedralAngle_def]
  exact InnerProductGeometry.angle_self_neg_of_ne_zero (s.barycentricGrad_ne_zero k)

/-- Every dihedral angle is nonnegative. -/
theorem dihedralAngle_nonneg {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    0 ≤ s.dihedralAngle k l :=
  InnerProductGeometry.angle_nonneg _ _

/-- Every dihedral angle is at most `π`. -/
theorem dihedralAngle_le_pi {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    s.dihedralAngle k l ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- Cosine of the interior dihedral angle in terms of the barycentric gradients. -/
theorem cos_dihedralAngle {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    Real.cos (s.dihedralAngle k l) =
      -⟪s.barycentricGrad k, s.barycentricGrad l⟫ /
        (‖s.barycentricGrad k‖ * ‖s.barycentricGrad l‖) := by
  rw [dihedralAngle_def, InnerProductGeometry.cos_angle, inner_neg_right, norm_neg, neg_div]

private lemma not_exists_smul_barycentricGrad {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ P n) {k l : Fin (n + 1)} (hkl : k ≠ l) (c : ℝ) :
    s.barycentricGrad l ≠ c • s.barycentricGrad k := by
  have hcard : 2 < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]; omega
  have hne_univ : ({k, l} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro heq
    have hle : Fintype.card (Fin (n + 1)) ≤ 2 := by
      rw [← Finset.card_univ, ← heq]
      exact Finset.card_le_two
    omega
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), m ∉ ({k, l} : Finset (Fin (n + 1))) := by
    by_contra h
    push Not at h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨hmk, hml⟩ := hm
  intro hEq
  have h := congrArg (fun v : V ↦ ⟪v, s.points l -ᵥ s.points m⟫) hEq
  simp only [inner_barycentricGrad_vsub_points, real_inner_smul_left, ↓reduceIte,
    hml, hkl.symm, hmk, sub_zero, sub_self, mul_zero] at h
  exact one_ne_zero h

/-- For `n ≥ 2` and distinct facets `k ≠ l`, the interior dihedral angle is strictly positive. -/
theorem dihedralAngle_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Affine.Simplex ℝ P n)
    {k l : Fin (n + 1)} (hkl : k ≠ l) : 0 < s.dihedralAngle k l := by
  refine lt_of_le_of_ne (s.dihedralAngle_nonneg k l) ?_
  intro h0
  rw [eq_comm, dihedralAngle_def,
    InnerProductGeometry.angle_eq_zero_iff] at h0
  obtain ⟨_, r, hr, hsmul⟩ := h0
  have hgl : s.barycentricGrad l = (-r) • s.barycentricGrad k := by
    rw [neg_smul, ← hsmul, neg_neg]
  exact not_exists_smul_barycentricGrad hn s hkl (-r) hgl

/-- For `n ≥ 2` and distinct facets `k ≠ l`, the interior dihedral angle is strictly less than
`π`. -/
theorem dihedralAngle_lt_pi {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Affine.Simplex ℝ P n)
    {k l : Fin (n + 1)} (hkl : k ≠ l) : s.dihedralAngle k l < Real.pi := by
  refine lt_of_le_of_ne (s.dihedralAngle_le_pi k l) ?_
  intro hpi
  rw [dihedralAngle_def, InnerProductGeometry.angle_eq_pi_iff] at hpi
  obtain ⟨_, r, hr, hsmul⟩ := hpi
  have hgl : s.barycentricGrad l = (-r) • s.barycentricGrad k := by
    rw [neg_smul, ← hsmul, neg_neg]
  exact not_exists_smul_barycentricGrad hn s hkl (-r) hgl

/-- For `n ≥ 2` and distinct facets `k ≠ l`, `0 < sin (s.dihedralAngle k l)`. -/
theorem sin_dihedralAngle_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Affine.Simplex ℝ P n)
    {k l : Fin (n + 1)} (hkl : k ≠ l) : 0 < Real.sin (s.dihedralAngle k l) :=
  Real.sin_pos_of_pos_of_lt_pi (s.dihedralAngle_pos hn hkl) (s.dihedralAngle_lt_pi hn hkl)

/-- Affine isometries preserve dihedral angles. -/
@[simp]
theorem dihedralAngle_map {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂)
    (k l : Fin (n + 1)) :
    (s.map f.toAffineMap f.injective).dihedralAngle k l = s.dihedralAngle k l := by
  rw [dihedralAngle_def, dihedralAngle_def, barycentricGrad_map, barycentricGrad_map,
    ← map_neg f.linearIsometry]
  exact f.linearIsometry.angle_map _ _

/-- Reindexing vertices permutes dihedral angles by `e.symm`. -/
@[simp]
theorem dihedralAngle_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) (k l : Fin (m + 1)) :
    (s.reindex e).dihedralAngle k l = s.dihedralAngle (e.symm k) (e.symm l) := by
  simp [dihedralAngle_def]

/-- **General `n`-dimensional stiffness inner-product formula.** For every `n`-simplex `s` (`n ≥ 1`)
and all `i, j : Fin (n + 1)`,
`|s| * ⟪∇λ_i, ∇λ_j⟫ = -(|F_i| * |F_j|) / (n² * |s|) * cos (α_{ij})`. -/
theorem volume_mul_inner_barycentricGrad {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.volume * ⟪s.barycentricGrad i, s.barycentricGrad j⟫ =
      -((s.faceOpposite i).volume * (s.faceOpposite j).volume) /
        ((n : ℝ) ^ 2 * s.volume) * Real.cos (s.dihedralAngle i j) := by
  rw [cos_dihedralAngle, norm_barycentricGrad_eq_faceOpposite_volume_div,
    norm_barycentricGrad_eq_faceOpposite_volume_div]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hv : s.volume ≠ 0 := s.volume_pos.ne'
  have hfi : (s.faceOpposite i).volume ≠ 0 := (s.faceOpposite i).volume_pos.ne'
  have hfj : (s.faceOpposite j).volume ≠ 0 := (s.faceOpposite j).volume_pos.ne'
  field_simp

/-- **Planar dihedral-angle identification.** In a Euclidean triangle `t`, the dihedral angle
`t.dihedralAngle i j` between edges opposite `i` and `j` equals the interior vertex angle
`∠ (t.points i) (t.points k) (t.points j)` at the third vertex `k`. -/
theorem triangle_dihedralAngle_eq_angle (t : Affine.Simplex ℝ P 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.dihedralAngle i j = EuclideanGeometry.angle (t.points i) (t.points k) (t.points j) := by
  let u : V := t.points i -ᵥ t.points k
  let v : V := t.points j -ᵥ t.points k
  have hspan_uv : ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
    intro x
    fin_cases x <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hu_mem : u ∈ vectorSpan ℝ (Set.range t.points) :=
    vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨k, rfl⟩
  have hv_mem : v ∈ vectorSpan ℝ (Set.range t.points) :=
    vsub_mem_vectorSpan ℝ ⟨j, rfl⟩ ⟨k, rfl⟩
  let D : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
  have hD_pos : 0 < D := by
    have hli : LinearIndependent ℝ ![u, v] := by
      let e : Fin 3 ≃ Fin 3 :=
        Equiv.ofBijective ![k, i, j]
          (Finite.injective_iff_bijective.mp fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all)
      have haff := (t.reindex e.symm).independent
      have hlin := affineIndependent_iff_linearIndependent_vsub ℝ (t.reindex e.symm).points 0
      have h0 : (t.reindex e.symm).points 0 = t.points k := by
        simp [e, Equiv.symm_symm]
      have h1 : (t.reindex e.symm).points 1 = t.points i := by
        simp [e, Equiv.symm_symm]
      have h2 : (t.reindex e.symm).points 2 = t.points j := by
        simp [e, Equiv.symm_symm]
      have hli' := hlin.mp haff
      have hli'' := hli'.comp
        (fun x : Fin 2 ↦ (⟨x.succ, Fin.succ_ne_zero x⟩ : {a : Fin 3 // a ≠ 0}))
        (fun a b hab ↦ Fin.succ_injective _ (congrArg Subtype.val hab))
      have hfun :
          ((fun a : {a : Fin 3 // a ≠ 0} ↦
              (t.reindex e.symm).points a -ᵥ (t.reindex e.symm).points 0) ∘
            (fun x : Fin 2 ↦ (⟨x.succ, Fin.succ_ne_zero x⟩ : {a : Fin 3 // a ≠ 0}))) =
            ![u, v] := by
        ext x
        fin_cases x
        · change (t.reindex e.symm).points 1 -ᵥ (t.reindex e.symm).points 0 = u
          rw [h1, h0]
        · change (t.reindex e.symm).points 2 -ᵥ (t.reindex e.symm).points 0 = v
          rw [h2, h0]
      rwa [hfun] at hli''
    have hpos := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
    rw [Matrix.det_fin_two] at hpos
    simpa [D, Matrix.gram_apply, real_inner_self_eq_norm_sq, real_inner_comm v u, sq] using hpos
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hgi : t.barycentricGrad i = D⁻¹ • (‖v‖ ^ 2 • u - ⟪u, v⟫ • v) := by
    symm
    refine t.barycentricGrad_eq_of_inner_vsub i
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_mem)
        (Submodule.smul_mem _ _ hv_mem))) ?_
    have hval (m : Fin 3) :
        ⟪D⁻¹ • (‖v‖ ^ 2 • u - ⟪u, v⟫ • v), t.points m -ᵥ t.points k⟫ =
          if m = i then 1 else 0 := by
      rcases hspan_uv m with hm | hm | hm
      · subst hm
        change ⟪D⁻¹ • (‖v‖ ^ 2 • u - ⟪u, v⟫ • v), u⟫ = if m = m then 1 else 0
        simp only [↓reduceIte, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_comm u v]
        have hnum : ‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, v⟫ * ⟪u, v⟫ = D := by dsimp [D]; ring
        rw [hnum, inv_mul_cancel₀ hD_ne]
      · subst hm
        change ⟪D⁻¹ • (‖v‖ ^ 2 • u - ⟪u, v⟫ • v), v⟫ = if m = i then 1 else 0
        simp only [hij.symm, ↓reduceIte, real_inner_smul_left, inner_sub_left,
          real_inner_self_eq_norm_sq]
        ring
      · subst hm
        simp [hik.symm]
    intro a b
    have hsub : t.points a -ᵥ t.points b =
        (t.points a -ᵥ t.points k) - (t.points b -ᵥ t.points k) := by simp
    rw [hsub, inner_sub_right, hval a, hval b]
  have hgj : t.barycentricGrad j = D⁻¹ • (-⟪u, v⟫ • u + ‖u‖ ^ 2 • v) := by
    symm
    refine t.barycentricGrad_eq_of_inner_vsub j
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu_mem)
        (Submodule.smul_mem _ _ hv_mem))) ?_
    have hval (m : Fin 3) :
        ⟪D⁻¹ • (-⟪u, v⟫ • u + ‖u‖ ^ 2 • v), t.points m -ᵥ t.points k⟫ =
          if m = j then 1 else 0 := by
      rcases hspan_uv m with hm | hm | hm
      · subst hm
        change ⟪D⁻¹ • (-⟪u, v⟫ • u + ‖u‖ ^ 2 • v), u⟫ = if m = j then 1 else 0
        simp only [hij, ↓reduceIte, real_inner_smul_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_comm v u]
        ring
      · subst hm
        change ⟪D⁻¹ • (-⟪u, v⟫ • u + ‖u‖ ^ 2 • v), v⟫ = if m = m then 1 else 0
        simp only [↓reduceIte, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
        have hnum : -⟪u, v⟫ * ⟪u, v⟫ + ‖u‖ ^ 2 * ‖v‖ ^ 2 = D := by dsimp [D]; ring
        rw [hnum, inv_mul_cancel₀ hD_ne]
      · subst hm
        simp [hjk.symm]
    intro a b
    have hsub : t.points a -ᵥ t.points b =
        (t.points a -ᵥ t.points k) - (t.points b -ᵥ t.points k) := by simp
    rw [hsub, inner_sub_right, hval a, hval b]
  have hgi_inner_u : ⟪t.barycentricGrad i, u⟫ = 1 := by
    simp [u, hik.symm]
  have hgi_inner_v : ⟪t.barycentricGrad i, v⟫ = 0 := by
    simp [v, hij.symm, hik.symm]
  have hgj_inner_u : ⟪t.barycentricGrad j, u⟫ = 0 := by
    simp [u, hij, hjk.symm]
  have hgj_inner_v : ⟪t.barycentricGrad j, v⟫ = 1 := by
    simp [v, hjk.symm]
  have hgi_sq : ‖t.barycentricGrad i‖ ^ 2 = D⁻¹ * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [← mul_one (‖v‖ ^ 2)]
    conv_lhs => rhs; rw [hgi]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hgi_inner_u, hgi_inner_v]
    ring
  have hgj_sq : ‖t.barycentricGrad j‖ ^ 2 = D⁻¹ * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [hgj]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hgj_inner_u, hgj_inner_v]
    ring
  have hgi_gj : ⟪t.barycentricGrad i, t.barycentricGrad j⟫ = -D⁻¹ * ⟪u, v⟫ := by
    conv_lhs => rhs; rw [hgj]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hgi_inner_u, hgi_inner_v]
    ring
  have hnorm_prod : ‖t.barycentricGrad i‖ * ‖t.barycentricGrad j‖ = D⁻¹ * (‖u‖ * ‖v‖) := by
    have hsq : (‖t.barycentricGrad i‖ * ‖t.barycentricGrad j‖) ^ 2 = (D⁻¹ * (‖u‖ * ‖v‖)) ^ 2 := by
      rw [mul_pow, hgi_sq, hgj_sq]
      ring
    have h1 : 0 ≤ ‖t.barycentricGrad i‖ * ‖t.barycentricGrad j‖ := by positivity
    have h2 : 0 ≤ D⁻¹ * (‖u‖ * ‖v‖) := by positivity
    nlinarith [sq_nonneg (‖t.barycentricGrad i‖ * ‖t.barycentricGrad j‖ - D⁻¹ * (‖u‖ * ‖v‖))]
  refine Real.injOn_cos
    ⟨t.dihedralAngle_nonneg i j, t.dihedralAngle_le_pi i j⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ?_
  rw [cos_dihedralAngle, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hgi_gj,
    hnorm_prod]
  field_simp
  rfl

/-- **Planar triangle cotangent stiffness formula.** For pairwise distinct vertices `i, j, k` of a
triangle `t`,
`t.volume * ⟪t.barycentricGrad i, t.barycentricGrad j⟫ = -(1 / 2) * cot (∠ p_i p_k p_j)`. -/
theorem triangle_volume_mul_inner_barycentricGrad (t : Affine.Simplex ℝ P 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.volume * ⟪t.barycentricGrad i, t.barycentricGrad j⟫ =
      -(1 / 2) * Real.cot (EuclideanGeometry.angle (t.points i) (t.points k) (t.points j)) := by
  have hface_dist (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (t.faceOpposite a).volume = dist (t.points b) (t.points c) := by
    rw [Affine.Simplex.volume_eq_dist, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
      Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | (simp [Fin.succAbove]; done)
      | (rw [dist_comm]; simp [Fin.succAbove])
  have hfi : (t.faceOpposite i).volume = dist (t.points k) (t.points j) :=
    hface_dist i k j hik hij hjk.symm
  have hfj : (t.faceOpposite j).volume = dist (t.points i) (t.points k) :=
    hface_dist j i k hij.symm hjk hik
  have hvol' : t.volume =
      2⁻¹ * dist (t.points i) (t.points k) * dist (t.points k) (t.points j) *
        Real.sin (EuclideanGeometry.angle (t.points i) (t.points k) (t.points j)) :=
    Affine.Triangle.volume_eq_mul_sin t hik hij hjk.symm
  have hsin_pos :
      0 < Real.sin (EuclideanGeometry.angle (t.points i) (t.points k) (t.points j)) := by
    rw [← triangle_dihedralAngle_eq_angle t hij hik hjk]
    exact t.sin_dihedralAngle_pos (by decide : 2 ≤ 2) hij
  have hd1 : dist (t.points i) (t.points k) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne hik)
  have hd2 : dist (t.points k) (t.points j) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne hjk.symm)
  rw [volume_mul_inner_barycentricGrad, triangle_dihedralAngle_eq_angle t hij hik hjk,
    hfi, hfj, hvol', Real.cot_eq_cos_div_sin]
  have hsin_ne :
      Real.sin (EuclideanGeometry.angle (t.points i) (t.points k) (t.points j)) ≠ 0 :=
    hsin_pos.ne'
  field_simp
  ring

end BarycentricGradAndDihedral

/-! ### 4. Cayley–Menger cofactor identity, Wirth–Dreiding theorem, and tetrahedral cotangent -/

section WirthDreidingAndCotangent

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Every vector in `vectorSpan ℝ (Set.range s.points)` expands in the edge vectors
`s.points j -ᵥ s.points 0` with coefficients `⟪s.barycentricGrad j, v⟫`. -/
private lemma sum_inner_barycentricGrad_smul_vsub {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    {v : V} (hv : v ∈ vectorSpan ℝ (Set.range s.points)) :
    ∑ j : Fin (n + 1), ⟪s.barycentricGrad j, v⟫ • (s.points j -ᵥ s.points 0) = v := by
  rw [← span_edgeVecs_eq_vectorSpan s] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [Fin.sum_univ_succ]
  simp only [vsub_self, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff :
      ⟪s.barycentricGrad j.succ, ∑ m : Fin n, c m • (s.points m.succ -ᵥ s.points 0)⟫ = c j := by
    rw [inner_sum]
    simp only [real_inner_smul_right, inner_barycentricGrad_vsub_points, Fin.succ_inj,
      (Fin.succ_ne_zero j).symm, ↓reduceIte, sub_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
  rw [hcoeff]

/-- **General Cayley–Menger cofactor–gradient identity.** For any `n`-simplex `s` (`n ≥ 1`) and
all vertex indices `k, l : Fin (n + 1)`, the `(k, l)` cofactor of `s.cayleyMengerMatrix` equals
`-(1 / 2) * s.cayleyMengerDet * ⟪s.barycentricGrad k, s.barycentricGrad l⟫`. -/
theorem cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) (k l : Fin (n + 1)) :
    s.cayleyMengerMatrix.cofactor k.castSucc l.castSucc =
      -(1 / 2 : ℝ) * s.cayleyMengerDet * ⟪s.barycentricGrad k, s.barycentricGrad l⟫ := by
  let x : Fin (n + 1) → V := fun i ↦ s.points i -ᵥ s.points 0
  let g : Fin (n + 1) → V := fun i ↦ s.barycentricGrad i
  have hx0 : x 0 = 0 := vsub_self _
  have hC_eq (i j : Fin (n + 1)) :
      s.cayleyMengerMatrix i.castSucc j.castSucc =
        ‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * ⟪x i, x j⟫ := by
    rw [cayleyMengerMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
    have hsub : s.points i -ᵥ s.points j = x i - x j := by simp [x]
    rw [hsub, norm_sub_sq_real]
    ring
  have hsum_inner_x_g (i m : Fin (n + 1)) :
      ∑ j : Fin (n + 1), ⟪x i, x j⟫ * ⟪g j, g m⟫ =
        (if i = m then 1 else 0) - (if (0 : Fin (n + 1)) = m then 1 else 0) := by
    have h1 : ∑ j : Fin (n + 1), ⟪x i, x j⟫ * ⟪g j, g m⟫ =
        ⟪x i, ∑ j : Fin (n + 1), ⟪g j, g m⟫ • x j⟫ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]
    rw [h1, sum_inner_barycentricGrad_smul_vsub s (s.barycentricGrad_mem_vectorSpan m),
      real_inner_comm]
    exact s.inner_barycentricGrad_vsub_points m i 0
  have hsum_Cg (i m : Fin (n + 1)) :
      ∑ j : Fin (n + 1), s.cayleyMengerMatrix i.castSucc j.castSucc * ⟪g j, g m⟫ =
        (∑ j : Fin (n + 1), ‖x j‖ ^ 2 * ⟪g j, g m⟫) -
          2 * ((if i = m then 1 else 0) - (if (0 : Fin (n + 1)) = m then 1 else 0)) := by
    have hsum_g : ∑ j : Fin (n + 1), ⟪g j, g m⟫ = 0 := by
      rw [← sum_inner, sum_barycentricGrad, inner_zero_left]
    simp_rw [hC_eq, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_g, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, hsum_inner_x_g]
  let b : Fin (n + 1) → ℝ := fun m ↦
    (1 / 2 : ℝ) * (∑ j : Fin (n + 1), ‖x j‖ ^ 2 * ⟪g j, g m⟫) +
      if (0 : Fin (n + 1)) = m then 1 else 0
  let c : ℝ :=
    -(1 / 2 : ℝ) * ∑ m : Fin (n + 1), ∑ j : Fin (n + 1), ‖x m‖ ^ 2 * ‖x j‖ ^ 2 * ⟪g j, g m⟫
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases c b j)
        (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ -(1 / 2 : ℝ) * ⟪g i', g j'⟫) j)
        i
  have hCB : s.cayleyMengerMatrix * B = 1 := by
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) p <;> refine Fin.lastCases ?_ (fun m ↦ ?_) q
    · simp only [cayleyMengerMatrix_last_castSucc, cayleyMengerMatrix_last_last, one_mul,
        zero_mul, add_zero, Matrix.one_apply_eq, B, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ m : Fin (n + 1), ∑ j : Fin (n + 1), ‖x j‖ ^ 2 * ⟪g j, g m⟫ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.mul_sum, ← inner_sum, sum_barycentricGrad, inner_zero_right, mul_zero]
      rw [h1, mul_zero, zero_add]
      simp
    · have hne : Fin.last (n + 1) ≠ m.castSucc := (Fin.castSucc_ne_last m).symm
      simp only [Matrix.one_apply_ne hne, cayleyMengerMatrix_last_castSucc,
        cayleyMengerMatrix_last_last, one_mul, zero_mul, add_zero, B, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, ← Finset.mul_sum, ← sum_inner, g,
        sum_barycentricGrad, inner_zero_left, mul_zero]
    · have hne : i.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i
      simp only [Matrix.one_apply_ne hne, cayleyMengerMatrix_castSucc_last, one_mul, B,
        Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hC0 : s.cayleyMengerMatrix i.castSucc (0 : Fin (n + 1)).castSucc = ‖x i‖ ^ 2 := by
        rw [hC_eq, hx0]
        simp
      have hterm (j : Fin (n + 1)) :
          s.cayleyMengerMatrix i.castSucc j.castSucc * b j =
            (1 / 2 : ℝ) * (∑ m : Fin (n + 1),
              ‖x m‖ ^ 2 * (s.cayleyMengerMatrix i.castSucc j.castSucc * ⟪g j, g m⟫)) +
            s.cayleyMengerMatrix i.castSucc j.castSucc *
              (if (0 : Fin (n + 1)) = j then 1 else 0) := by
        simp only [b, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [real_inner_comm (g m) (g j)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hsum_Cg]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hC0]
      have hsum_inner :
          ∑ m : Fin (n + 1),
              ‖x m‖ ^ 2 * ((∑ j : Fin (n + 1), ‖x j‖ ^ 2 * ⟪g j, g m⟫) -
                2 * ((if i = m then 1 else 0) - (if (0 : Fin (n + 1)) = m then 1 else 0))) =
            (∑ m : Fin (n + 1), ∑ j : Fin (n + 1), ‖x m‖ ^ 2 * ‖x j‖ ^ 2 * ⟪g j, g m⟫) -
              2 * ‖x i‖ ^ 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        congr 1
        have hsub_term :
            ∑ m : Fin (n + 1),
                ‖x m‖ ^ 2 * (2 * if i = m then 1 else 0) -
              ∑ m : Fin (n + 1),
                ‖x m‖ ^ 2 * (2 * if (0 : Fin (n + 1)) = m then 1 else 0) =
              2 * ‖x i‖ ^ 2 := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            hx0, norm_zero, zero_pow two_ne_zero]
          ring
        exact hsub_term
      rw [hsum_inner]
      simp only [c]
      ring
    · simp only [cayleyMengerMatrix_castSucc_last, one_mul, B, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.one_apply, Fin.castSucc_inj]
      have hterm :
          ∑ j : Fin (n + 1),
              s.cayleyMengerMatrix i.castSucc j.castSucc * (-(1 / 2 : ℝ) * ⟪g j, g m⟫) =
            -(1 / 2 : ℝ) * ∑ j : Fin (n + 1),
              s.cayleyMengerMatrix i.castSucc j.castSucc * ⟪g j, g m⟫ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hterm, hsum_Cg]
      simp only [b]
      split_ifs <;> ring
  have hcof_eq : s.cayleyMengerMatrix.cofactor = s.cayleyMengerDet • B := by
    have hadj : s.cayleyMengerMatrix.adjugate = s.cayleyMengerDet • B := by
      calc
        s.cayleyMengerMatrix.adjugate
            = s.cayleyMengerMatrix.adjugate * (s.cayleyMengerMatrix * B) := by
              rw [hCB, Matrix.mul_one]
        _ = (s.cayleyMengerMatrix.adjugate * s.cayleyMengerMatrix) * B := by
              rw [Matrix.mul_assoc]
        _ = (s.cayleyMengerDet • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) * B := by
              rw [Matrix.adjugate_mul, cayleyMengerDet_def]
        _ = s.cayleyMengerDet • B := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.cofactor_eq_adjugate_of_isSymm s.isSymm_cayleyMengerMatrix, hadj]
  have hentry := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
    M k.castSucc l.castSucc) hcof_eq
  simpa [B, g, smul_eq_mul, mul_assoc, mul_left_comm] using hentry

/-- **Wirth–Dreiding dihedral-angle theorem.** For any tetrahedron `T` and vertices `k, l : Fin 4`,
`cos (T.dihedralAngle k l) = T.cayleyMengerCofactor k l / √(D_k * D_l)`. -/
theorem cos_dihedralAngle_eq_cayleyMengerCofactor_div (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    Real.cos (T.dihedralAngle k l) =
      T.cayleyMengerCofactor k l /
        Real.sqrt (T.cayleyMengerFaceMinor k * T.cayleyMengerFaceMinor l) := by
  have hDpos : 0 < T.cayleyMengerDet := T.cayleyMengerDet_three_pos
  have hkl : T.cayleyMengerCofactor k l =
      -(1 / 2 : ℝ) * T.cayleyMengerDet * ⟪T.barycentricGrad k, T.barycentricGrad l⟫ := by
    rw [cayleyMengerCofactor_eq_cofactor, cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner]
  have hkk : T.cayleyMengerFaceMinor k =
      -(1 / 2 : ℝ) * T.cayleyMengerDet * ‖T.barycentricGrad k‖ ^ 2 := by
    rw [← cayleyMengerCofactor_self, cayleyMengerCofactor_eq_cofactor,
      cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner, real_inner_self_eq_norm_sq]
  have hll : T.cayleyMengerFaceMinor l =
      -(1 / 2 : ℝ) * T.cayleyMengerDet * ‖T.barycentricGrad l‖ ^ 2 := by
    rw [← cayleyMengerCofactor_self, cayleyMengerCofactor_eq_cofactor,
      cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner, real_inner_self_eq_norm_sq]
  have hsqrt :
      Real.sqrt (T.cayleyMengerFaceMinor k * T.cayleyMengerFaceMinor l) =
        (1 / 2 : ℝ) * T.cayleyMengerDet * (‖T.barycentricGrad k‖ * ‖T.barycentricGrad l‖) := by
    have hprod :
        T.cayleyMengerFaceMinor k * T.cayleyMengerFaceMinor l =
          ((1 / 2 : ℝ) * T.cayleyMengerDet *
            (‖T.barycentricGrad k‖ * ‖T.barycentricGrad l‖)) ^ 2 := by
      rw [hkk, hll]
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [cos_dihedralAngle, hkl, hsqrt]
  have hDne : T.cayleyMengerDet ≠ 0 := hDpos.ne'
  have hnk : ‖T.barycentricGrad k‖ ≠ 0 := norm_ne_zero_iff.mpr (T.barycentricGrad_ne_zero k)
  have hnl : ‖T.barycentricGrad l‖ ≠ 0 := norm_ne_zero_iff.mpr (T.barycentricGrad_ne_zero l)
  field_simp

/-- **Tetrahedral volume-sine identity.** For pairwise distinct vertices `i, j, k, l` of a
tetrahedron `T`,
`T.volume = (2 / 3) * (|F_k| * |F_l| / |ℓ_{ij}|) * sin (T.dihedralAngle k l)`. -/
theorem tetrahedron_volume_eq_mul_sin_dihedralAngle (T : Affine.Simplex ℝ P 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.volume =
      (2 / 3 : ℝ) *
        ((T.faceOpposite k).volume * (T.faceOpposite l).volume / dist (T.points i) (T.points j)) *
        Real.sin (T.dihedralAngle k l) := by
  have hfk_pos : 0 < (T.faceOpposite k).volume := (T.faceOpposite k).volume_pos
  have hfl_pos : 0 < (T.faceOpposite l).volume := (T.faceOpposite l).volume_pos
  have hvol_pos : 0 < T.volume := T.volume_pos
  have hdist_pos : 0 < dist (T.points i) (T.points j) :=
    dist_pos.mpr (T.independent.injective.ne hij)
  have hsin_pos : 0 < Real.sin (T.dihedralAngle k l) :=
    T.sin_dihedralAngle_pos (by decide : 2 ≤ 3) hkl
  have hprod_D :
      T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k =
        256 * (T.faceOpposite k).volume ^ 2 * (T.faceOpposite l).volume ^ 2 := by
    rw [cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq,
      cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq]
    ring
  have hprod_pos : 0 < T.cayleyMengerFaceMinor k * T.cayleyMengerFaceMinor l := by
    rw [mul_comm, hprod_D]
    positivity
  have hjac := T.cayleyMengerFaceMinor_mul_eq_cofactor_sq_add hij hik hil hjk hjl hkl
  have hcos_sq :
      Real.cos (T.dihedralAngle k l) ^ 2 =
        T.cayleyMengerCofactor k l ^ 2 /
          (T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k) := by
    rw [cos_dihedralAngle_eq_cayleyMengerCofactor_div, div_pow, Real.sq_sqrt hprod_pos.le,
      mul_comm (T.cayleyMengerFaceMinor k)]
  have hsin_sq :
      Real.sin (T.dihedralAngle k l) ^ 2 =
        (3 / 2 * dist (T.points i) (T.points j) * T.volume /
          ((T.faceOpposite k).volume * (T.faceOpposite l).volume)) ^ 2 := by
    have h1 : Real.sin (T.dihedralAngle k l) ^ 2 = 1 - Real.cos (T.dihedralAngle k l) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (T.dihedralAngle k l)]
    rw [h1, hcos_sq]
    have hDne : T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k ≠ 0 := by
      rw [mul_comm]; exact hprod_pos.ne'
    have hnum :
        1 - T.cayleyMengerCofactor k l ^ 2 /
            (T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k) =
          (2 * dist (T.points i) (T.points j) ^ 2 * T.cayleyMengerDet) /
            (T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k) := by
      rw [one_sub_div hDne]
      congr 1
      linarith
    rw [hnum, cayleyMengerDet_three, hprod_D]
    have hfk_ne : (T.faceOpposite k).volume ≠ 0 := hfk_pos.ne'
    have hfl_ne : (T.faceOpposite l).volume ≠ 0 := hfl_pos.ne'
    field_simp
    ring
  have hsin_eq :
      Real.sin (T.dihedralAngle k l) =
        3 / 2 * dist (T.points i) (T.points j) * T.volume /
          ((T.faceOpposite k).volume * (T.faceOpposite l).volume) := by
    have hrhs_nonneg :
        0 ≤ 3 / 2 * dist (T.points i) (T.points j) * T.volume /
          ((T.faceOpposite k).volume * (T.faceOpposite l).volume) := by positivity
    nlinarith [sq_nonneg (Real.sin (T.dihedralAngle k l) -
      3 / 2 * dist (T.points i) (T.points j) * T.volume /
        ((T.faceOpposite k).volume * (T.faceOpposite l).volume))]
  rw [hsin_eq]
  have hfk_ne : (T.faceOpposite k).volume ≠ 0 := hfk_pos.ne'
  have hfl_ne : (T.faceOpposite l).volume ≠ 0 := hfl_pos.ne'
  have hd_ne : dist (T.points i) (T.points j) ≠ 0 := hdist_pos.ne'
  field_simp

/-- **Tetrahedral cotangent stiffness formula.** For pairwise distinct vertices `i, j, k, l` of a
tetrahedron `T`,
`T.volume * ⟪T.barycentricGrad i, T.barycentricGrad j⟫ = -(1 / 6) * |ℓ_{kl}| * cot (α_{ij})`. -/
theorem tetrahedron_volume_mul_inner_barycentricGrad (T : Affine.Simplex ℝ P 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.volume * ⟪T.barycentricGrad i, T.barycentricGrad j⟫ =
      -(1 / 6 : ℝ) * dist (T.points k) (T.points l) * Real.cot (T.dihedralAngle i j) := by
  have hvol := T.tetrahedron_volume_eq_mul_sin_dihedralAngle hkl hik.symm hjk.symm hil.symm
    hjl.symm hij
  have hsin_ne : Real.sin (T.dihedralAngle i j) ≠ 0 :=
    (T.sin_dihedralAngle_pos (by decide : 2 ≤ 3) hij).ne'
  have hfi_ne : (T.faceOpposite i).volume ≠ 0 := (T.faceOpposite i).volume_pos.ne'
  have hfj_ne : (T.faceOpposite j).volume ≠ 0 := (T.faceOpposite j).volume_pos.ne'
  have hd_ne : dist (T.points k) (T.points l) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne hkl)
  rw [volume_mul_inner_barycentricGrad, hvol, Real.cot_eq_cos_div_sin]
  norm_num
  field_simp
  ring

/-- **Lebesgue-integral tetrahedral cotangent stiffness formula.** For a tetrahedron `T` in
`EuclideanSpace ℝ (Fin 3)` and pairwise distinct vertices `i, j, k, l`,
`∫ x in T.closedInterior, ⟪∇λ_j, ∇λ_i⟫ = -(1 / 6) * |ℓ_{kl}| * cot (α_{ij})`. -/
theorem tetrahedron_setIntegral_inner_barycentricGrad
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ _ in T.closedInterior, ⟪T.barycentricGrad j, T.barycentricGrad i⟫ =
      -(1 / 6 : ℝ) * dist (T.points k) (T.points l) * Real.cot (T.dihedralAngle i j) := by
  rw [setIntegral_inner_barycentricGrad, real_inner_comm]
  exact T.tetrahedron_volume_mul_inner_barycentricGrad hij hik hil hjk hjl hkl

end WirthDreidingAndCotangent

/-! ### 5. Non-vacuity and sharpness witnesses in `EuclideanSpace ℝ (Fin 3)` -/

section TetrahedronWitnesses

/-- The canonical Euclidean right tetrahedron `stdEuclideanSimplex 3` has volume `1 / 6`. -/
theorem stdEuclideanSimplex_three_volume : (stdEuclideanSimplex 3).volume = 1 / 6 := by
  have hgram :
      Matrix.gram ℝ (fun i : Fin 3 ↦
        (stdEuclideanSimplex 3).points i.succ -ᵥ (stdEuclideanSimplex 3).points 0) = 1 := by
    ext i j
    simp [Matrix.gram_apply, Matrix.one_apply, stdEuclideanSimplex_points_succ,
      stdEuclideanSimplex_points_zero, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hsq := det_gram_eq_factorial_mul_volume_sq (stdEuclideanSimplex 3)
  rw [hgram, Matrix.det_one] at hsq
  norm_num [Nat.factorial] at hsq
  have hpos : 0 < (stdEuclideanSimplex 3).volume := (stdEuclideanSimplex 3).volume_pos
  nlinarith

/-- The canonical Euclidean right tetrahedron `stdEuclideanSimplex 3` has Cayley–Menger
determinant `8`. -/
theorem stdEuclideanSimplex_three_cayleyMengerDet :
    (stdEuclideanSimplex 3).cayleyMengerDet = 8 := by
  rw [cayleyMengerDet_three, stdEuclideanSimplex_three_volume]
  norm_num

/-- For `i : Fin 3`, the `(i + 1)`-st barycentric gradient of `stdEuclideanSimplex 3` is the
standard unit vector `EuclideanSpace.single i 1`. -/
theorem stdEuclideanSimplex_three_barycentricGrad_succ (i : Fin 3) :
    (stdEuclideanSimplex 3).barycentricGrad i.succ = EuclideanSpace.single i (1 : ℝ) := by
  symm
  refine (stdEuclideanSimplex 3).barycentricGrad_eq_of_inner_vsub i.succ ?_ ?_
  · rw [← span_edgeVecs_eq_vectorSpan]
    refine Submodule.subset_span ⟨i, ?_⟩
    simp [stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_zero]
  · intro a b
    have hval (m : Fin 4) :
        ⟪EuclideanSpace.single i (1 : ℝ), (stdEuclideanSimplex 3).points m⟫ =
          if m = i.succ then 1 else 0 := by
      refine Fin.cases ?_ (fun m' ↦ ?_) m
      · simp [stdEuclideanSimplex_points_zero, (Fin.succ_ne_zero i).symm]
      · rw [stdEuclideanSimplex_points_succ, EuclideanSpace.inner_single_left,
          PiLp.single_apply]
        simp [eq_comm, Fin.succ_inj]
    rw [vsub_eq_sub, inner_sub_right, hval a, hval b]

/-- The `0`-th barycentric gradient of `stdEuclideanSimplex 3` is `-∑ i, e_i`. -/
theorem stdEuclideanSimplex_three_barycentricGrad_zero :
    (stdEuclideanSimplex 3).barycentricGrad 0 =
      -∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ) := by
  have hsum := (stdEuclideanSimplex 3).sum_barycentricGrad
  rw [Fin.sum_univ_succ] at hsum
  simp_rw [stdEuclideanSimplex_three_barycentricGrad_succ] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Every dihedral angle of `stdEuclideanSimplex 3` between distinct facets is nonobtuse
(`≤ π / 2`). -/
theorem stdEuclideanSimplex_three_dihedralAngle_le_pi_div_two {k l : Fin 4} (hkl : k ≠ l) :
    (stdEuclideanSimplex 3).dihedralAngle k l ≤ Real.pi / 2 := by
  have hcos_nonneg : 0 ≤ Real.cos ((stdEuclideanSimplex 3).dihedralAngle k l) := by
    rw [cos_dihedralAngle]
    refine div_nonneg (neg_nonneg.mpr ?_) (by positivity)
    revert hkl
    refine Fin.cases ?_ (fun k' ↦ ?_) k <;> refine Fin.cases ?_ (fun l' ↦ ?_) l <;> intro hkl
    · exact absurd rfl hkl
    · rw [stdEuclideanSimplex_three_barycentricGrad_zero,
        stdEuclideanSimplex_three_barycentricGrad_succ, inner_neg_left, sum_inner]
      simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
    · rw [stdEuclideanSimplex_three_barycentricGrad_zero,
        stdEuclideanSimplex_three_barycentricGrad_succ, inner_neg_right, inner_sum]
      simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
    · have hne : k' ≠ l' := fun h ↦ hkl (congrArg Fin.succ h)
      simp [stdEuclideanSimplex_three_barycentricGrad_succ, EuclideanSpace.inner_single_left, hne]
  by_contra hgt
  push Not at hgt
  have hneg : Real.cos ((stdEuclideanSimplex 3).dihedralAngle k l) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hgt
      (lt_of_le_of_lt ((stdEuclideanSimplex 3).dihedralAngle_le_pi k l) (by linarith [Real.pi_pos]))
  linarith

/-- Vertices `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, `(0,-1,1)` in `EuclideanSpace ℝ (Fin 3)` of a
tetrahedron with an obtuse dihedral angle along the edge joining vertices `0` and `1`. -/
noncomputable def obtuseTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases 0
    (Fin.cases (EuclideanSpace.single 0 (1 : ℝ))
      (Fin.cases (EuclideanSpace.single 1 (1 : ℝ))
        (fun _ ↦ -EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ))))

/-- Definitional unfolding of `Affine.Simplex.obtuseTetrahedronVertices`. -/
theorem obtuseTetrahedronVertices_def :
    obtuseTetrahedronVertices =
      Fin.cases 0
        (Fin.cases (EuclideanSpace.single 0 (1 : ℝ))
          (Fin.cases (EuclideanSpace.single 1 (1 : ℝ))
            (fun _ ↦ -EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ)))) :=
  rfl

@[simp, grind =]
theorem obtuseTetrahedronVertices_zero : obtuseTetrahedronVertices 0 = 0 := rfl

@[simp, grind =]
theorem obtuseTetrahedronVertices_one :
    obtuseTetrahedronVertices 1 = EuclideanSpace.single 0 (1 : ℝ) := rfl

@[simp, grind =]
theorem obtuseTetrahedronVertices_two :
    obtuseTetrahedronVertices 2 = EuclideanSpace.single 1 (1 : ℝ) := rfl

@[simp, grind =]
theorem obtuseTetrahedronVertices_three :
    obtuseTetrahedronVertices 3 =
      -EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ) := rfl

/-- The edge vectors of `obtuseTetrahedronVertices` from vertex `0` are linearly independent. -/
theorem linearIndependent_obtuseTetrahedronVertices :
    LinearIndependent ℝ
      (fun i : Fin 3 ↦ obtuseTetrahedronVertices i.succ - obtuseTetrahedronVertices 0) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  simp only [Fin.sum_univ_three, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    PiLp.zero_apply, smul_eq_mul, obtuseTetrahedronVertices_zero, sub_zero,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl, obtuseTetrahedronVertices_one,
    obtuseTetrahedronVertices_two, obtuseTetrahedronVertices_three, PiLp.single_apply]
    at h0 h1 h2
  norm_num at h0 h1 h2
  fin_cases i
  · exact h0
  · change c 1 = 0; linarith
  · exact h2

/-- Explicit tetrahedron in `EuclideanSpace ℝ (Fin 3)` with vertices `(0,0,0)`, `(1,0,0)`,
`(0,1,0)`, and `(0,-1,1)`, having an obtuse dihedral angle between faces opposite `2` and `3`. -/
noncomputable def obtuseTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ofLinearIndependentSubZero obtuseTetrahedronVertices linearIndependent_obtuseTetrahedronVertices

/-- Definitional unfolding of `Affine.Simplex.obtuseTetrahedron`. -/
theorem obtuseTetrahedron_def :
    obtuseTetrahedron =
      ofLinearIndependentSubZero obtuseTetrahedronVertices
        linearIndependent_obtuseTetrahedronVertices := rfl

/-- The `2`-nd barycentric gradient of `obtuseTetrahedron` is `(0, 1, 1)`. -/
theorem obtuseTetrahedron_barycentricGrad_two :
    obtuseTetrahedron.barycentricGrad 2 =
      EuclideanSpace.single 1 (1 : ℝ) + EuclideanSpace.single 2 (1 : ℝ) := by
  symm
  refine obtuseTetrahedron.barycentricGrad_eq_of_inner_vsub 2 ?_ ?_
  · rw [← span_edgeVecs_eq_vectorSpan]
    have hmem (k : Fin 3) :
        obtuseTetrahedron.points k.succ -ᵥ obtuseTetrahedron.points 0 ∈
          Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
            obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) :=
      Submodule.subset_span ⟨k, rfl⟩
    have h2 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
          obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) := by
      simpa [obtuseTetrahedron_def] using hmem 1
    have h3 : -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
          obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) := by
      simpa [obtuseTetrahedron_def] using hmem 2
    have hcomb :
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
          (2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      ext j; fin_cases j <;> simp; ring
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h2) h3
  · intro a b
    have hval (m : Fin 4) :
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
          obtuseTetrahedron.points m⟫ = if m = 2 then 1 else 0 := by
      fin_cases m <;>
        simp [obtuseTetrahedron_def, inner_add_left, inner_add_right, inner_neg_right,
          EuclideanSpace.inner_single_left]
    rw [vsub_eq_sub, inner_sub_right, hval a, hval b]

/-- The `3`-rd barycentric gradient of `obtuseTetrahedron` is `(0, 0, 1)`. -/
theorem obtuseTetrahedron_barycentricGrad_three :
    obtuseTetrahedron.barycentricGrad 3 = EuclideanSpace.single 2 (1 : ℝ) := by
  symm
  refine obtuseTetrahedron.barycentricGrad_eq_of_inner_vsub 3 ?_ ?_
  · rw [← span_edgeVecs_eq_vectorSpan]
    have hmem (k : Fin 3) :
        obtuseTetrahedron.points k.succ -ᵥ obtuseTetrahedron.points 0 ∈
          Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
            obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) :=
      Submodule.subset_span ⟨k, rfl⟩
    have h2 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
          obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) := by
      simpa [obtuseTetrahedron_def] using hmem 1
    have h3 : -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (fun i : Fin 3 ↦
          obtuseTetrahedron.points i.succ -ᵥ obtuseTetrahedron.points 0)) := by
      simpa [obtuseTetrahedron_def] using hmem 2
    have hcomb :
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      ext j; fin_cases j <;> simp
    rw [hcomb]
    exact Submodule.add_mem _ h2 h3
  · intro a b
    have hval (m : Fin 4) :
        ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), obtuseTetrahedron.points m⟫ =
          if m = 3 then 1 else 0 := by
      fin_cases m <;>
        simp [obtuseTetrahedron_def, inner_add_right, inner_neg_right,
          EuclideanSpace.inner_single_left]
    rw [vsub_eq_sub, inner_sub_right, hval a, hval b]

/-- The dihedral angle of `obtuseTetrahedron` between faces opposite `2` and `3` is strictly
obtuse (`> π / 2`). -/
theorem obtuseTetrahedron_dihedralAngle_two_three_gt :
    Real.pi / 2 < obtuseTetrahedron.dihedralAngle 2 3 := by
  have hcos_neg : Real.cos (obtuseTetrahedron.dihedralAngle 2 3) < 0 := by
    rw [cos_dihedralAngle, obtuseTetrahedron_barycentricGrad_two,
      obtuseTetrahedron_barycentricGrad_three]
    have hinner :
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = 1 := by
      simp [inner_add_left, EuclideanSpace.inner_single_left]
    rw [hinner]
    have hden :
        0 < ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ *
          ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ := by
      have h1 :
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by
        rw [← obtuseTetrahedron_barycentricGrad_two]
        exact obtuseTetrahedron.barycentricGrad_ne_zero 2
      have h2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by
        rw [← obtuseTetrahedron_barycentricGrad_three]
        exact obtuseTetrahedron.barycentricGrad_ne_zero 3
      positivity
    exact div_neg_of_neg_of_pos (by norm_num) hden
  by_contra hle
  push Not at hle
  have hcos_nonneg : 0 ≤ Real.cos (obtuseTetrahedron.dihedralAngle 2 3) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [obtuseTetrahedron.dihedralAngle_nonneg 2 3, Real.pi_pos], hle⟩
  linarith

/-- Non-vacuity witness: there exists a nondegenerate tetrahedron in `EuclideanSpace ℝ (Fin 3)`
whose dihedral angles are all nonobtuse (`≤ π / 2`). -/
theorem exists_nonobtuse_tetrahedron :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      ∀ k l : Fin 4, k ≠ l → T.dihedralAngle k l ≤ Real.pi / 2 :=
  ⟨stdEuclideanSimplex 3, fun _ _ hkl ↦ stdEuclideanSimplex_three_dihedralAngle_le_pi_div_two hkl⟩

/-- Sharpness witness: there exists a nondegenerate tetrahedron in `EuclideanSpace ℝ (Fin 3)`
having an obtuse dihedral angle (`> π / 2`). -/
theorem exists_obtuse_dihedralAngle_tetrahedron :
    ∃ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      ∃ k l : Fin 4, k ≠ l ∧ Real.pi / 2 < T.dihedralAngle k l :=
  ⟨obtuseTetrahedron, 2, 3, by decide, obtuseTetrahedron_dihedralAngle_two_three_gt⟩

end TetrahedronWitnesses

end Affine.Simplex
