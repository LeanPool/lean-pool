/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/Tetrahedron.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.DihedralStiffness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Tetrahedra, Disphenoids, and Euclidean Rigidity

This module develops metric, volumetric, angular, and rigidity results for Euclidean simplices and
tetrahedra built directly on `Affine.Simplex`:

* **Universal simplex inradius--volume identity**: for any $n$-simplex $s$ ($n \ge 1$) in a
  Euclidean affine space, $r(s) = n\,\mathrm{vol}(s) / \sum_i \mathrm{vol}(F_i)$, together with the
  tetrahedral specialization $r(s) = 3\,\mathrm{vol}(s) / \sum_i \mathrm{vol}(F_i)$.
* **Outward unit normals, dihedral angles, and Minkowski closure**: for $3$-simplices in
  $\mathbb{R}^3$, `Affine.Simplex.outwardUnitNormal` and `Affine.Simplex.dihedralAngle` with unit
  norm, face orthogonality, height inner-product identity, cosine formula, affine-isometry and
  reindexing equivariance, and Minkowski face-vector closure
  $\sum_i \mathrm{vol}(F_i)\,\nu_i(s) = 0$.
* **Gram-matrix and distance rigidity, and normal-Gram similarity**: existence of linear and affine
  isometry equivalences matching families with equal inner products or pairwise distances in a
  finite-dimensional real inner product space, and similarity of two tetrahedra in $\mathbb{R}^3$
  with equal outward-normal Gram matrices.
* **General Varignon theorem**: parallelogram edge identities, rectangle and rhombus
  characterizations, and diagonal orthogonality for skew quadrilaterals in Euclidean affine spaces.
* **Disphenoids (`Affine.Simplex.IsDisphenoid`)**: equal face areas, equal altitudes, closed-form
  inradius formulas, mutually orthogonal bimedians meeting at the centroid, coincidence of centroid,
  circumcenter, and incenter, and equality of opposite dihedral angles in $\mathbb{R}^3$.
* **Explicit three-dimensional witnesses**: the regular tetrahedron on
  $(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)$ (a disphenoid with volume $8/3$ and inradius
  $1/\sqrt{3}$) and the orthogonal corner tetrahedron on $(0,0,0), (1,0,0), (0,1,0), (0,0,1)$
  (not a disphenoid).

## Main declarations

* `Affine.Simplex.inradius_eq_mul_volume_div_sum_faceVolume`,
  `Affine.Simplex.inradius_eq_three_mul_volume_div_sum_faceVolume`
* `Affine.Simplex.outwardUnitNormal`,
  `Affine.Simplex.norm_outwardUnitNormal`,
  `Affine.Simplex.outwardUnitNormal_mem_faceOpposite_orthogonal`,
  `Affine.Simplex.inner_outwardUnitNormal_sub_vertex`,
  `Affine.Simplex.outwardUnitNormal_eq_neg_height_smul_barycentricGrad`,
  `Affine.Simplex.dihedralAngle_eq_pi_sub_angle_outwardUnitNormal`,
  `Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal`,
  `Affine.Simplex.sum_faceVolume_smul_outwardUnitNormal_eq_zero`
* `EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq`,
  `EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq`,
  `Affine.Simplex.exists_homothety_of_outwardUnitNormal_inner_eq`
* `EuclideanGeometry.varignon_parallelogram`,
  `EuclideanGeometry.varignon_rectangle_iff`,
  `EuclideanGeometry.varignon_rhombus_iff`,
  `EuclideanGeometry.varignon_diagonals_orthogonal_iff`
* `Affine.Simplex.IsDisphenoid`,
  `Affine.Simplex.IsDisphenoid.faceOpposite_volume_eq`,
  `Affine.Simplex.IsDisphenoid.height_eq`,
  `Affine.Simplex.IsDisphenoid.inradius_eq`,
  `Affine.Simplex.IsDisphenoid.inradius_eq_height_div_four`,
  `Affine.Simplex.midpoint_bimedian_eq_centroid`,
  `Affine.Simplex.IsDisphenoid.bimedians_orthogonal`,
  `Affine.Simplex.IsDisphenoid.centroid_eq_circumcenter`,
  `Affine.Simplex.IsDisphenoid.centroid_eq_incenter`,
  `Affine.Simplex.IsDisphenoid.dihedralAngle_opposite_eq`
* `EuclideanGeometry.regularTetrahedron`, `EuclideanGeometry.orthogonalCornerTetrahedron`,
  `EuclideanGeometry.exists_isDisphenoid_and_not_isDisphenoid_euclideanFinThree`
-/

@[expose] public section

open scoped Congruent EuclideanGeometry RealInnerProductSpace

/-! ### Universal $n$-simplex inradius--volume formula -/

namespace Affine.Simplex

section InradiusVolume

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For every $n$-simplex $s$ ($n \ge 1$) in a Euclidean affine space, its inradius satisfies
$r(s) = n\,\mathrm{vol}(s) / \sum_{i} \mathrm{vol}(F_i)$. -/
theorem inradius_eq_mul_volume_div_sum_faceVolume {n : ℕ} [NeZero n]
    (s : Affine.Simplex ℝ P n) :
    s.inradius = (n : ℝ) * s.volume / ∑ i : Fin (n + 1), (s.faceOpposite i).volume := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hvol_pos : 0 < s.volume := s.volume_pos
  have hterm : ∀ i : Fin (n + 1),
      (s.height i)⁻¹ = (s.faceOpposite i).volume / ((n : ℝ) * s.volume) := by
    intro i
    have hveq : s.volume = (n : ℝ)⁻¹ * s.height i * (s.faceOpposite i).volume := s.volume_eq i
    have hh : s.height i ≠ 0 := (s.height_pos i).ne'
    have hnv : (n : ℝ) * s.volume ≠ 0 := by positivity
    have hmul : s.height i * (s.faceOpposite i).volume = (n : ℝ) * s.volume := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn0] at hveq
      linarith
    rw [eq_div_iff hnv, inv_mul_eq_iff_eq_mul₀ hh, ← hmul, mul_comm]
  have hsum_pos : 0 < ∑ i : Fin (n + 1), (s.faceOpposite i).volume :=
    Finset.sum_pos (fun i _ ↦ (s.faceOpposite i).volume_pos) Finset.univ_nonempty
  have hsum : ∑ i : Fin (n + 1), s.excenterWeightsUnnorm ∅ i =
      (∑ i : Fin (n + 1), (s.faceOpposite i).volume) / ((n : ℝ) * s.volume) := by
    simp_rw [excenterWeightsUnnorm_empty_apply, hterm, ← Finset.sum_div]
  rw [inradius_eq_abs_inv_sum, hsum, inv_div,
    abs_of_pos (div_pos (mul_pos hn_pos hvol_pos) hsum_pos)]

/-- Tetrahedral specialization ($n = 3$) of
`Affine.Simplex.inradius_eq_mul_volume_div_sum_faceVolume`:
$r(s) = 3\,\mathrm{vol}(s) / \sum_{i} \mathrm{vol}(F_i)$. -/
theorem inradius_eq_three_mul_volume_div_sum_faceVolume (s : Affine.Simplex ℝ P 3) :
    s.inradius = 3 * s.volume / ∑ i : Fin 4, (s.faceOpposite i).volume := by
  simpa using s.inradius_eq_mul_volume_div_sum_faceVolume

end InradiusVolume

/-! ### Outward unit normals, dihedral angles, and Minkowski closure in $\mathbb{R}^3$ -/

section NormalsAndDihedral

/-- The outward unit normal to the face opposite vertex $i$ of a $3$-simplex in $\mathbb{R}^3$,
defined as $h_i^{-1}(q_i -_{\mathrm{v}} p_i)$ where $q_i$ is the altitude foot of $p_i$. -/
noncomputable def outwardUnitNormal (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i)

/-- Definitional unfolding of `Affine.Simplex.outwardUnitNormal`. -/
theorem outwardUnitNormal_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    s.outwardUnitNormal i = (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i) :=
  rfl

/-- Every outward unit normal of a $3$-simplex in $\mathbb{R}^3$ has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_outwardUnitNormal (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    ‖s.outwardUnitNormal i‖ = 1 := by
  rw [outwardUnitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (s.height_pos i).le),
    ← dist_eq_norm_vsub', ← height, inv_mul_cancel₀ (s.height_pos i).ne']

/-- The outward unit normal to the face opposite vertex $i$ is orthogonal to the direction subspace
of that face. -/
theorem outwardUnitNormal_mem_faceOpposite_orthogonal
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    s.outwardUnitNormal i ∈
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
  rw [outwardUnitNormal_def]
  exact Submodule.smul_mem _ _ (EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal
    (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i))

/-- The inner product of the outward unit normal $\nu_i(s)$ with the edge vector $p_j - p_i$
($j \ne i$) equals the altitude height $h_i$. -/
theorem inner_outwardUnitNormal_sub_vertex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {i j : Fin 4} (hji : j ≠ i) :
    ⟪s.outwardUnitNormal i, s.points j - s.points i⟫ = s.height i := by
  have h1 := s.inner_vsub_vsub_altitudeFoot_eq_height_sq hji.symm
  rw [outwardUnitNormal_def, real_inner_smul_left, ← vsub_eq_sub,
    ← neg_vsub_eq_vsub_rev (s.points i) (s.altitudeFoot i),
    ← neg_vsub_eq_vsub_rev (s.points i) (s.points j),
    inner_neg_neg, real_inner_comm, h1, sq, inv_mul_cancel_left₀ (s.height_pos i).ne']

private lemma inner_outwardUnitNormal_sub_eq_zero
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {i j k : Fin 4}
    (hji : j ≠ i) (hki : k ≠ i) :
    ⟪s.outwardUnitNormal i, s.points j - s.points k⟫ = 0 := by
  have hmem : s.points j -ᵥ s.points k ∈
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction :=
    AffineSubspace.vsub_mem_direction
      (s.points_mem_affineSpan_faceOpposite.mpr hji)
      (s.points_mem_affineSpan_faceOpposite.mpr hki)
  rw [← vsub_eq_sub]
  exact Submodule.inner_left_of_mem_orthogonal hmem
    (s.outwardUnitNormal_mem_faceOpposite_orthogonal i)

/-- The outward unit normal equals `-h_i • ∇λ_i`, connecting `outwardUnitNormal` to
`Affine.Simplex.barycentricGrad` from
`PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness`. -/
theorem outwardUnitNormal_eq_neg_height_smul_barycentricGrad
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    s.outwardUnitNormal i = -(s.height i • s.barycentricGrad i) := by
  rw [outwardUnitNormal_def, barycentricGrad_def, ← neg_smul, smul_smul,
    ← neg_vsub_eq_vsub_rev (s.points i) (s.altitudeFoot i), smul_neg, ← neg_smul]
  congr 1
  have hh : s.height i ≠ 0 := (s.height_pos i).ne'
  field_simp

/-- The general dihedral angle `s.dihedralAngle i j` (from
`PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness`) equals
`π - angle (s.outwardUnitNormal i) (s.outwardUnitNormal j)` for `3`-simplices in `ℝ³`. -/
theorem dihedralAngle_eq_pi_sub_angle_outwardUnitNormal
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    s.dihedralAngle i j =
      Real.pi - InnerProductGeometry.angle (s.outwardUnitNormal i) (s.outwardUnitNormal j) := by
  rw [dihedralAngle_def, outwardUnitNormal_eq_neg_height_smul_barycentricGrad,
    outwardUnitNormal_eq_neg_height_smul_barycentricGrad,
    InnerProductGeometry.angle_neg_neg,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (s.height_pos i),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (s.height_pos j),
    InnerProductGeometry.angle_neg_right]

/-- The cosine of the dihedral angle $\theta_{ij}(s)$ equals
$-\langle \nu_i(s), \nu_j(s) \rangle$ in terms of outward unit normals. -/
theorem cos_dihedralAngle_eq_neg_inner_outwardUnitNormal
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    Real.cos (s.dihedralAngle i j) = -⟪s.outwardUnitNormal i, s.outwardUnitNormal j⟫ := by
  rw [dihedralAngle_eq_pi_sub_angle_outwardUnitNormal, Real.cos_pi_sub,
    InnerProductGeometry.cos_angle, s.norm_outwardUnitNormal i, s.norm_outwardUnitNormal j,
    mul_one, div_one]

/-- Pushing a $3$-simplex in $\mathbb{R}^3$ forward by an affine isometry transforms its outward
unit normals by the linear part of the isometry. -/
@[simp]
theorem outwardUnitNormal_map (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (f : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    (s.map f.toAffineMap f.injective).outwardUnitNormal i =
      f.linearIsometry (s.outwardUnitNormal i) := by
  rw [outwardUnitNormal_def, outwardUnitNormal_def, s.height_map f i, s.altitudeFoot_map f i,
    Affine.Simplex.map_points, Function.comp_apply, map_smul, AffineIsometry.map_vsub,
    AffineIsometry.coe_toAffineMap]

/-- Reindexing a $3$-simplex in $\mathbb{R}^3$ permutes its outward unit normals accordingly. -/
@[simp]
theorem outwardUnitNormal_reindex (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (s.reindex e).outwardUnitNormal i = s.outwardUnitNormal (e.symm i) := by
  rw [outwardUnitNormal_def, outwardUnitNormal_def, s.height_reindex e, s.altitudeFoot_reindex e,
    Affine.Simplex.reindex_points]
  rfl

/-- **Minkowski face-vector closure**: for every $3$-simplex $s$ in $\mathbb{R}^3$, the sum of the
face-area-weighted outward unit normals vanishes. -/
theorem sum_faceVolume_smul_outwardUnitNormal_eq_zero
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ∑ i : Fin 4, (s.faceOpposite i).volume • s.outwardUnitNormal i = 0 := by
  have hterm : ∀ i : Fin 4,
      (s.faceOpposite i).volume • s.outwardUnitNormal i =
        (-(3 * s.volume)) • ((s.height i)⁻¹ ^ 2 • (s.points i -ᵥ s.altitudeFoot i)) := by
    intro i
    have hveq : s.volume = (3 : ℝ)⁻¹ * s.height i * (s.faceOpposite i).volume := by
      simpa using s.volume_eq i
    have hh : s.height i ≠ 0 := (s.height_pos i).ne'
    have hfv : (s.faceOpposite i).volume = 3 * s.volume * (s.height i)⁻¹ := by
      field_simp [hh] at hveq ⊢
      linarith
    rw [outwardUnitNormal_def, ← neg_vsub_eq_vsub_rev (s.points i) (s.altitudeFoot i),
      smul_neg, smul_neg, hfv, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.smul_sum, s.sum_inv_height_sq_smul_vsub_eq_zero, smul_zero]

end NormalsAndDihedral

end Affine.Simplex

/-! ### Euclidean congruence, Gram-matrix rigidity, and normal-Gram similarity -/

namespace EuclideanGeometry

section Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gram-matrix rigidity**: in a finite-dimensional real inner product space $E$, any two indexed
families $u, v : \iota \to E$ with identical pairwise inner products are related by a global linear
isometry equivalence $L : E \simeq_{\mathrm{li}} E$ with $L(u_i) = v_i$ for all $i$. -/
theorem exists_linearIsometryEquiv_of_inner_eq {ι : Type*} (u v : ι → E)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (u i) = v i := by
  classical
  have hnorm_sum : ∀ f : ι →₀ ℝ,
      ‖Finsupp.linearCombination ℝ v f‖ = ‖Finsupp.linearCombination ℝ u f‖ := by
    intro f
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp_rw [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  let Φ : (ι →₀ ℝ) →ₗ[ℝ] S :=
    (Finsupp.linearCombination ℝ u).codRestrict S fun f ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨x, hx⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨f, hf⟩
    exact ⟨f, Subtype.ext (by simpa [Φ, Finsupp.linearCombination_apply] using hf)⟩
  let Ψ : (ι →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ v
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have hfu : Finsupp.linearCombination ℝ u f = 0 := congrArg Subtype.val hf
    have hnv : ‖Finsupp.linearCombination ℝ v f‖ = 0 := by rw [hnorm_sum f, hfu, norm_zero]
    exact norm_eq_zero.mp hnv
  let L₀_lin : S →ₗ[ℝ] E :=
    (Submodule.liftQ (LinearMap.ker Φ) Ψ hker).comp
      (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm.toLinearMap
  have hL₀_apply : ∀ f : ι →₀ ℝ, L₀_lin (Φ f) = Ψ f := fun f ↦ by
    change Submodule.liftQ (LinearMap.ker Φ) Ψ hker
      ((LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm (Φ f)) = Ψ f
    have hq : (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm (Φ f) =
        Submodule.Quotient.mk f := by
      apply (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).injective
      simp [LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [hq, Submodule.liftQ_apply]
  have hL₀_norm : ∀ x : S, ‖L₀_lin x‖ = ‖x‖ := by
    intro x
    rcases hΦ_surj x with ⟨f, rfl⟩
    rw [hL₀_apply]
    exact hnorm_sum f
  let L₀ : S →ₗᵢ[ℝ] E := ⟨L₀_lin, hL₀_norm⟩
  let L : E ≃ₗᵢ[ℝ] E := L₀.extend.toLinearIsometryEquiv rfl
  refine ⟨L, fun i ↦ ?_⟩
  have hmem : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hΦs : Φ (Finsupp.single i (1 : ℝ)) = ⟨u i, hmem⟩ := by
    ext
    simp [Φ]
  calc
    L (u i) = L₀.extend (⟨u i, hmem⟩ : S) := rfl
    _ = L₀ ⟨u i, hmem⟩ := L₀.extend_apply ⟨u i, hmem⟩
    _ = L₀_lin (Φ (Finsupp.single i 1)) := by rw [hΦs]; rfl
    _ = Ψ (Finsupp.single i 1) := hL₀_apply (Finsupp.single i 1)
    _ = v i := by simp [Ψ]

/-- **Pairwise-distance rigidity**: in a finite-dimensional real inner product space $E$, any two
nonempty indexed point families $p, q : \iota \to E$ with identical pairwise distances are related
by a global affine isometry equivalence $f : E \simeq_{\mathrm{ai}} E$ with $f(p_i) = q_i$ for all
$i$. -/
theorem exists_affineIsometryEquiv_of_dist_eq {ι : Type*} [Nonempty ι] (p q : ι → E)
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ i, f (p i) = q i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinner : ∀ i j, ⟪p i - p i₀, p j - p i₀⟫ = ⟪q i - q i₀, q j - q i₀⟫ := by
    intro i j
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      h i i₀, h j i₀, h i j]
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq (fun i ↦ p i - p i₀)
    (fun i ↦ q i - q i₀) hinner
  let f : E ≃ᵃⁱ[ℝ] E :=
    ((AffineIsometryEquiv.vaddConst ℝ (p i₀)).symm.trans L.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (q i₀))
  refine ⟨f, fun i ↦ ?_⟩
  have hi := hL i
  simp [f, vsub_eq_sub, vadd_eq_add, hi]

end Rigidity

end EuclideanGeometry

namespace Affine.Simplex

/-- **Normal-Gram similarity theorem**: if two $3$-simplices $s_1, s_2$ in $\mathbb{R}^3$ have
identical Gram matrices of outward unit normals, then $s_2$ is obtained from $s_1$ by a linear
isometry equivalence followed by a positive homothety and a translation. -/
theorem exists_homothety_of_outwardUnitNormal_inner_eq
    (s₁ s₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (h : ∀ i j : Fin 4,
      ⟪s₁.outwardUnitNormal i, s₁.outwardUnitNormal j⟫ =
        ⟪s₂.outwardUnitNormal i, s₂.outwardUnitNormal j⟫) :
    ∃ (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (c : ℝ)
      (t : EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ ∀ i : Fin 4, s₂.points i = c • L (s₁.points i) + t := by
  obtain ⟨L, hL⟩ := EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq
    s₁.outwardUnitNormal s₂.outwardUnitNormal h
  let fL : EuclideanSpace ℝ (Fin 3) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    L.toLinearIsometry.toAffineIsometry
  let s₁' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
    s₁.map fL.toAffineMap fL.injective
  have hnorm_eq : ∀ i : Fin 4, s₁'.outwardUnitNormal i = s₂.outwardUnitNormal i := fun i ↦
    (s₁.outwardUnitNormal_map fL i).trans (hL i)
  have hli : LinearIndependent ℝ (fun k : Fin 3 ↦ s₂.outwardUnitNormal k.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have hinner : ⟪∑ m : Fin 3, a m • s₂.outwardUnitNormal m.succ,
        s₂.points k.succ - s₂.points 0⟫ = 0 := by
      rw [ha, inner_zero_left]
    rw [sum_inner] at hinner
    have hterm : ∀ m : Fin 3,
        ⟪a m • s₂.outwardUnitNormal m.succ, s₂.points k.succ - s₂.points 0⟫ =
          if m = k then -(a k * s₂.height k.succ) else 0 := by
      intro m
      rw [real_inner_smul_left]
      split_ifs with hmk
      · subst hmk
        have h1 := s₂.inner_outwardUnitNormal_sub_vertex (Fin.succ_ne_zero m).symm
        rw [← neg_sub (s₂.points 0) (s₂.points m.succ), inner_neg_right, h1, mul_neg]
      · have hne : k.succ ≠ m.succ := fun heq ↦ hmk (Fin.succ_injective _ heq).symm
        have h0 := s₂.inner_outwardUnitNormal_sub_eq_zero hne (Fin.succ_ne_zero m).symm
        rw [h0, mul_zero]
    simp_rw [hterm] at hinner
    rw [Finset.sum_ite_eq'] at hinner
    simp only [Finset.mem_univ, ↓reduceIte, neg_eq_zero, mul_eq_zero] at hinner
    exact hinner.resolve_right (s₂.height_pos k.succ).ne'
  have hspan :
      Submodule.span ℝ (Set.range fun k : Fin 3 ↦ s₂.outwardUnitNormal k.succ) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hM₁ := s₁'.sum_faceVolume_smul_outwardUnitNormal_eq_zero
  have hM₂ := s₂.sum_faceVolume_smul_outwardUnitNormal_eq_zero
  simp_rw [hnorm_eq] at hM₁
  rw [Fin.sum_univ_succ] at hM₁ hM₂
  set r : ℝ := (s₂.faceOpposite 0).volume / (s₁'.faceOpposite 0).volume
  have hr_pos : 0 < r := div_pos (s₂.faceOpposite 0).volume_pos (s₁'.faceOpposite 0).volume_pos
  have hcomb : ∑ k : Fin 3,
      ((s₂.faceOpposite k.succ).volume - r * (s₁'.faceOpposite k.succ).volume) •
        s₂.outwardUnitNormal k.succ = 0 := by
    have h0 : (s₂.faceOpposite 0).volume = r * (s₁'.faceOpposite 0).volume :=
      (div_mul_cancel₀ _ (s₁'.faceOpposite 0).volume_pos.ne').symm
    have hsub :
        ∑ k : Fin 3, (s₂.faceOpposite k.succ).volume • s₂.outwardUnitNormal k.succ -
          r • ∑ k : Fin 3,
            (s₁'.faceOpposite k.succ).volume • s₂.outwardUnitNormal k.succ = 0 := by
      have h1 :
          ∑ k : Fin 3, (s₂.faceOpposite k.succ).volume • s₂.outwardUnitNormal k.succ =
            -((s₂.faceOpposite 0).volume • s₂.outwardUnitNormal 0) :=
        eq_neg_of_add_eq_zero_right hM₂
      have h2 :
          ∑ k : Fin 3, (s₁'.faceOpposite k.succ).volume • s₂.outwardUnitNormal k.succ =
            -((s₁'.faceOpposite 0).volume • s₂.outwardUnitNormal 0) :=
        eq_neg_of_add_eq_zero_right hM₁
      rw [h1, h2, h0, smul_neg, smul_smul, sub_self]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
    simpa only [smul_smul, sub_smul] using hsub
  have hface_ratio :
      ∀ i : Fin 4, (s₂.faceOpposite i).volume = r * (s₁'.faceOpposite i).volume := by
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact (div_mul_cancel₀ _ (s₁'.faceOpposite 0).volume_pos.ne').symm
    · have hk := Fintype.linearIndependent_iff.mp hli _ hcomb k
      linarith
  set c : ℝ := (s₂.volume / s₁'.volume) / r
  have hc_pos : 0 < c := div_pos (div_pos s₂.volume_pos s₁'.volume_pos) hr_pos
  have hheight_ratio : ∀ i : Fin 4, s₂.height i = c * s₁'.height i := by
    intro i
    have hv₁ :
        s₁'.volume = (3 : ℝ)⁻¹ * s₁'.height i * (s₁'.faceOpposite i).volume := by
      simpa using s₁'.volume_eq i
    have hv₂ : s₂.volume = (3 : ℝ)⁻¹ * s₂.height i * (s₂.faceOpposite i).volume := by
      simpa using s₂.volume_eq i
    rw [hface_ratio i] at hv₂
    have hf₁ : (s₁'.faceOpposite i).volume ≠ 0 := (s₁'.faceOpposite i).volume_pos.ne'
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hvs₁ : s₁'.volume ≠ 0 := s₁'.volume_pos.ne'
    have hmul : s₂.height i * (r * (s₁'.faceOpposite i).volume) =
        c * s₁'.height i * (r * (s₁'.faceOpposite i).volume) := by
      have h1 : s₂.height i * (r * (s₁'.faceOpposite i).volume) = 3 * s₂.volume := by linarith
      have h2 : s₁'.height i * (s₁'.faceOpposite i).volume = 3 * s₁'.volume := by linarith
      rw [h1]
      dsimp only [c]
      field_simp [hr0, hvs₁]
      linarith
    exact mul_right_cancel₀ (mul_ne_zero hr0 hf₁) hmul
  let t : EuclideanSpace ℝ (Fin 3) := s₂.points 0 - c • s₁'.points 0
  refine ⟨L, c, t, hc_pos, fun i ↦ ?_⟩
  have hdiff : s₂.points i - s₂.points 0 = c • (s₁'.points i - s₁'.points 0) := by
    have horth : ∀ k : Fin 3,
        ⟪s₂.outwardUnitNormal k.succ,
          (s₂.points i - s₂.points 0) - c • (s₁'.points i - s₁'.points 0)⟫ = 0 := by
      intro k
      rw [inner_sub_right, real_inner_smul_right]
      by_cases hik : i = k.succ
      · subst hik
        have h2 := s₂.inner_outwardUnitNormal_sub_vertex (Fin.succ_ne_zero k).symm
        have h1 := s₁'.inner_outwardUnitNormal_sub_vertex (Fin.succ_ne_zero k).symm
        rw [← hnorm_eq k.succ]
        rw [← neg_sub (s₂.points 0) (s₂.points k.succ),
          ← neg_sub (s₁'.points 0) (s₁'.points k.succ), inner_neg_right, inner_neg_right,
          hnorm_eq k.succ, h2, ← hnorm_eq k.succ, h1, hheight_ratio k.succ]
        ring
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · have h2 := s₂.inner_outwardUnitNormal_sub_eq_zero hik (Fin.succ_ne_zero k).symm
          have h1 := s₁'.inner_outwardUnitNormal_sub_eq_zero hik (Fin.succ_ne_zero k).symm
          rw [h2, ← hnorm_eq k.succ, h1, mul_zero, sub_zero]
    have hmem_orth : (s₂.points i - s₂.points 0) - c • (s₁'.points i - s₁'.points 0) ∈
        (Submodule.span ℝ (Set.range fun k : Fin 3 ↦ s₂.outwardUnitNormal k.succ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ ↦ ⟪u, _⟫ = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨k, rfl⟩
      exact horth k
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem_orth
    exact hmem_orth
  have hs1'_pt : s₁'.points i = L (s₁.points i) := rfl
  have hs1'0 : s₁'.points 0 = L (s₁.points 0) := rfl
  calc
    s₂.points i = (s₂.points i - s₂.points 0) + s₂.points 0 := (sub_add_cancel _ _).symm
    _ = c • (s₁'.points i - s₁'.points 0) + s₂.points 0 := by rw [hdiff]
    _ = c • L (s₁.points i) + t := by
      rw [hs1'_pt, hs1'0]
      simp only [t, hs1'0, smul_sub]
      abel

end Affine.Simplex

/-! ### General Varignon theorem for skew quadrilaterals -/

namespace EuclideanGeometry

section Varignon

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma midpoint_vsub_midpoint_cancel_right (a b c : P) :
    midpoint ℝ a c -ᵥ midpoint ℝ b c = (1 / 2 : ℝ) • (a -ᵥ b) := by
  rw [← vsub_sub_vsub_cancel_right (midpoint ℝ a c) (midpoint ℝ b c) c,
    midpoint_vsub_right, midpoint_vsub_right, ← smul_sub, vsub_sub_vsub_cancel_right,
    invOf_eq_inv, one_div]

/-- **Varignon parallelogram side-vector identity (first pair)**: for any four points
$p_0, p_1, p_2, p_3$, the side $m_{12} -_{\mathrm{v}} m_{01}$ of the midpoint quadrilateral equals
$m_{23} -_{\mathrm{v}} m_{30}$ and equals $\frac{1}{2}(p_2 -_{\mathrm{v}} p_0)$. -/
theorem varignon_parallelogram_side_one (p₀ p₁ p₂ p₃ : P) :
    midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₀ p₁ = (1 / 2 : ℝ) • (p₂ -ᵥ p₀) ∧
      midpoint ℝ p₂ p₃ -ᵥ midpoint ℝ p₃ p₀ = (1 / 2 : ℝ) • (p₂ -ᵥ p₀) :=
  ⟨by rw [midpoint_comm p₁ p₂, midpoint_vsub_midpoint_cancel_right],
   by rw [midpoint_comm p₃ p₀, midpoint_vsub_midpoint_cancel_right]⟩

/-- **Varignon parallelogram side-vector identity (second pair)**: for any four points
$p_0, p_1, p_2, p_3$, the side $m_{30} -_{\mathrm{v}} m_{01}$ of the midpoint quadrilateral equals
$m_{23} -_{\mathrm{v}} m_{12}$ and equals $\frac{1}{2}(p_3 -_{\mathrm{v}} p_1)$. -/
theorem varignon_parallelogram_side_two (p₀ p₁ p₂ p₃ : P) :
    midpoint ℝ p₃ p₀ -ᵥ midpoint ℝ p₀ p₁ = (1 / 2 : ℝ) • (p₃ -ᵥ p₁) ∧
      midpoint ℝ p₂ p₃ -ᵥ midpoint ℝ p₁ p₂ = (1 / 2 : ℝ) • (p₃ -ᵥ p₁) :=
  ⟨by rw [midpoint_comm p₀ p₁, midpoint_vsub_midpoint_cancel_right],
   by rw [midpoint_comm p₂ p₃, midpoint_vsub_midpoint_cancel_right]⟩

/-- **Varignon's parallelogram theorem** for any skew quadrilateral $(p_0, p_1, p_2, p_3)$: opposite
sides of the midpoint quadrilateral are equal and parallel to half the corresponding diagonals. -/
theorem varignon_parallelogram (p₀ p₁ p₂ p₃ : P) :
    midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₀ p₁ =
        midpoint ℝ p₂ p₃ -ᵥ midpoint ℝ p₃ p₀ ∧
      midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₀ p₁ = (1 / 2 : ℝ) • (p₂ -ᵥ p₀) ∧
      midpoint ℝ p₃ p₀ -ᵥ midpoint ℝ p₀ p₁ = (1 / 2 : ℝ) • (p₃ -ᵥ p₁) := by
  obtain ⟨h1, h2⟩ := varignon_parallelogram_side_one p₀ p₁ p₂ p₃
  obtain ⟨h3, _⟩ := varignon_parallelogram_side_two p₀ p₁ p₂ p₃
  exact ⟨h1.trans h2.symm, h1, h3⟩

/-- **Varignon rectangle characterization**: the midpoint parallelogram of $(p_0, p_1, p_2, p_3)$ is
a rectangle if and only if the diagonals $p_2 -_{\mathrm{v}} p_0$ and $p_3 -_{\mathrm{v}} p_1$ are
orthogonal. -/
theorem varignon_rectangle_iff (p₀ p₁ p₂ p₃ : P) :
    ⟪midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₀ p₁,
        midpoint ℝ p₃ p₀ -ᵥ midpoint ℝ p₀ p₁⟫ = 0 ↔
      ⟪p₂ -ᵥ p₀, p₃ -ᵥ p₁⟫ = 0 := by
  obtain ⟨_, h1, h3⟩ := varignon_parallelogram p₀ p₁ p₂ p₃
  rw [h1, h3, real_inner_smul_left, real_inner_smul_right]
  constructor <;> intro h <;> linarith

/-- **Varignon rhombus characterization**: the midpoint parallelogram of $(p_0, p_1, p_2, p_3)$ is a
rhombus if and only if the diagonals have equal length $d(p_0, p_2) = d(p_1, p_3)$. -/
theorem varignon_rhombus_iff (p₀ p₁ p₂ p₃ : P) :
    dist (midpoint ℝ p₀ p₁) (midpoint ℝ p₁ p₂) =
        dist (midpoint ℝ p₀ p₁) (midpoint ℝ p₃ p₀) ↔
      dist p₀ p₂ = dist p₁ p₃ := by
  obtain ⟨_, h1, h3⟩ := varignon_parallelogram p₀ p₁ p₂ p₃
  rw [dist_comm (midpoint ℝ p₀ p₁), dist_comm (midpoint ℝ p₀ p₁), dist_eq_norm_vsub V,
    dist_eq_norm_vsub V, h1, h3, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm p₂ p₀, dist_comm p₃ p₁]
  constructor <;> intro h <;> linarith

/-- **Varignon diagonal orthogonality**: the diagonals $m_{23} -_{\mathrm{v}} m_{01}$ and
$m_{12} -_{\mathrm{v}} m_{30}$ of the midpoint parallelogram are orthogonal if and only if
$d(p_0, p_2) = d(p_1, p_3)$. -/
theorem varignon_diagonals_orthogonal_iff (p₀ p₁ p₂ p₃ : P) :
    ⟪midpoint ℝ p₂ p₃ -ᵥ midpoint ℝ p₀ p₁,
        midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₃ p₀⟫ = 0 ↔
      dist p₀ p₂ = dist p₁ p₃ := by
  obtain ⟨h1, h2⟩ := varignon_parallelogram_side_one p₀ p₁ p₂ p₃
  obtain ⟨h3, _⟩ := varignon_parallelogram_side_two p₀ p₁ p₂ p₃
  have hdiag1 : midpoint ℝ p₂ p₃ -ᵥ midpoint ℝ p₀ p₁ =
      (1 / 2 : ℝ) • (p₂ -ᵥ p₀) + (1 / 2 : ℝ) • (p₃ -ᵥ p₁) := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ p₂ p₃) (midpoint ℝ p₃ p₀)
      (midpoint ℝ p₀ p₁), h2, h3]
  have hdiag2 : midpoint ℝ p₁ p₂ -ᵥ midpoint ℝ p₃ p₀ =
      (1 / 2 : ℝ) • (p₂ -ᵥ p₀) - (1 / 2 : ℝ) • (p₃ -ᵥ p₁) := by
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ p₁ p₂) (midpoint ℝ p₃ p₀)
      (midpoint ℝ p₀ p₁), h1, h3]
  rw [hdiag1, hdiag2, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_comm ((1 / 2 : ℝ) • (p₃ -ᵥ p₁)) ((1 / 2 : ℝ) • (p₂ -ᵥ p₀)),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V,
    dist_comm p₂ p₀, dist_comm p₃ p₁]
  constructor
  · intro h
    have hsq : dist p₀ p₂ ^ 2 = dist p₁ p₃ ^ 2 := by linarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  · intro h
    rw [h]
    ring

end Varignon

end EuclideanGeometry

/-! ### Disphenoids (isosceles tetrahedra) -/

namespace Affine.Simplex

section Disphenoid

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A $3$-simplex is a *disphenoid* (isosceles tetrahedron) if every pair of opposite edges has
equal length. -/
def IsDisphenoid (s : Affine.Simplex ℝ P 3) : Prop :=
  dist (s.points 0) (s.points 1) = dist (s.points 2) (s.points 3) ∧
    dist (s.points 0) (s.points 2) = dist (s.points 1) (s.points 3) ∧
    dist (s.points 0) (s.points 3) = dist (s.points 1) (s.points 2)

/-- Characterization of `Affine.Simplex.IsDisphenoid` by equality of the three opposite edge
pairs. -/
@[simp, grind =]
theorem isDisphenoid_iff (s : Affine.Simplex ℝ P 3) :
    s.IsDisphenoid ↔
      dist (s.points 0) (s.points 1) = dist (s.points 2) (s.points 3) ∧
        dist (s.points 0) (s.points 2) = dist (s.points 1) (s.points 3) ∧
        dist (s.points 0) (s.points 3) = dist (s.points 1) (s.points 2) :=
  Iff.rfl

private lemma triangle_volume_eq_of_side_eq (t₁ t₂ : Affine.Triangle ℝ P)
    (h01 : dist (t₁.points 0) (t₁.points 1) = dist (t₂.points 0) (t₂.points 1))
    (h12 : dist (t₁.points 1) (t₁.points 2) = dist (t₂.points 1) (t₂.points 2))
    (h20 : dist (t₁.points 2) (t₁.points 0) = dist (t₂.points 2) (t₂.points 0)) :
    t₁.volume = t₂.volume := by
  have hcong :
      ![t₁.points 0, t₁.points 1, t₁.points 2] ≅
        ![t₂.points 0, t₂.points 1, t₂.points 2] :=
    EuclideanGeometry.side_side_side h01 h12 h20
  have hang : ∠ (t₁.points 0) (t₁.points 1) (t₁.points 2) =
      ∠ (t₂.points 0) (t₂.points 1) (t₂.points 2) :=
    EuclideanGeometry.angle_eq_of_congruent hcong 0 1 2
  rw [t₁.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide)
      (by decide),
    t₂.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide)
      (by decide),
    h01, h12, hang]

/-- All four triangular faces of a disphenoid have equal area. -/
theorem IsDisphenoid.faceOpposite_volume_eq {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid)
    (i j : Fin 4) : (s.faceOpposite i).volume = (s.faceOpposite j).volume := by
  rcases hs with ⟨h01, h02, h03⟩
  have hface : ∀ k : Fin 4, (s.faceOpposite k).volume = (s.faceOpposite 0).volume := by
    intro k
    have hs0 : (s.faceOpposite 0).points 0 = s.points 1 ∧
        (s.faceOpposite 0).points 1 = s.points 2 ∧
        (s.faceOpposite 0).points 2 = s.points 3 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
    fin_cases k
    · rfl
    · let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
      change (s.faceOpposite 1).volume = (s.faceOpposite 0).volume
      rw [← (s.faceOpposite 1).volume_reindex e]
      have h10 : (s.faceOpposite 1).points 0 = s.points 0 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h11 : (s.faceOpposite 1).points 1 = s.points 2 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h12 : (s.faceOpposite 1).points 2 = s.points 3 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      refine triangle_volume_eq_of_side_eq _ _ ?_ ?_ ?_ <;>
        simp only [reindex_points, Function.comp_apply, e,
          Equiv.symm_swap, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl,
          Equiv.swap_apply_left, Equiv.swap_apply_right, hs0.1, hs0.2.1, hs0.2.2, h10, h11, h12]
      · exact h03
      · exact dist_comm _ _
      · exact (dist_comm _ _).trans (h02.trans (dist_comm _ _))
    · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
      change (s.faceOpposite 2).volume = (s.faceOpposite 0).volume
      rw [← (s.faceOpposite 2).volume_reindex e]
      have h20 : (s.faceOpposite 2).points 0 = s.points 0 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h21 : (s.faceOpposite 2).points 1 = s.points 1 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h22 : (s.faceOpposite 2).points 2 = s.points 3 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have he0 : e.symm 0 = 2 := by decide
      have he1 : e.symm 1 = 0 := by decide
      have he2 : e.symm 2 = 1 := by decide
      refine triangle_volume_eq_of_side_eq _ _ ?_ ?_ ?_ <;>
        simp only [reindex_points, Function.comp_apply,
          he0, he1, he2, hs0.1, hs0.2.1, hs0.2.2, h20, h21, h22]
      · exact (dist_comm _ _).trans h03
      · exact h01
      · exact dist_comm _ _
    · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
      change (s.faceOpposite 3).volume = (s.faceOpposite 0).volume
      rw [← (s.faceOpposite 3).volume_reindex e]
      have h30 : (s.faceOpposite 3).points 0 = s.points 0 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h31 : (s.faceOpposite 3).points 1 = s.points 1 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      have h32 : (s.faceOpposite 3).points 2 = s.points 2 := by
        simp [faceOpposite_point_eq_point_succAbove, Fin.succAbove]
      refine triangle_volume_eq_of_side_eq _ _ ?_ ?_ ?_ <;>
        simp only [reindex_points, Function.comp_apply, e,
          Equiv.symm_swap, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl,
          Equiv.swap_apply_left, Equiv.swap_apply_right, hs0.1, hs0.2.1, hs0.2.2, h30, h31, h32]
      · exact dist_comm _ _
      · exact (dist_comm _ _).trans h01
      · exact h02.trans (dist_comm _ _)
  rw [hface i, hface j]

/-- All four altitudes of a disphenoid have equal length. -/
theorem IsDisphenoid.height_eq {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid) (i j : Fin 4) :
    s.height i = s.height j := by
  have hi : s.volume = (3 : ℝ)⁻¹ * s.height i * (s.faceOpposite i).volume := by
    simpa using s.volume_eq i
  have hj : s.volume = (3 : ℝ)⁻¹ * s.height j * (s.faceOpposite j).volume := by
    simpa using s.volume_eq j
  rw [hs.faceOpposite_volume_eq i j] at hi
  have hf : (s.faceOpposite j).volume ≠ 0 := (s.faceOpposite j).volume_pos.ne'
  have hmul : s.height i * (s.faceOpposite j).volume = s.height j * (s.faceOpposite j).volume := by
    linarith
  exact mul_right_cancel₀ hf hmul

/-- The inradius of a disphenoid equals $3\,\mathrm{vol}(s) / (4\,\mathrm{vol}(F_0))$. -/
theorem IsDisphenoid.inradius_eq {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid) :
    s.inradius = 3 * s.volume / (4 * (s.faceOpposite 0).volume) := by
  rw [s.inradius_eq_three_mul_volume_div_sum_faceVolume]
  have hsum : ∑ i : Fin 4, (s.faceOpposite i).volume = 4 * (s.faceOpposite 0).volume := by
    simp_rw [hs.faceOpposite_volume_eq _ 0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum]

/-- The inradius of a disphenoid equals one quarter of every altitude height. -/
theorem IsDisphenoid.inradius_eq_height_div_four {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid)
    (i : Fin 4) : s.inradius = s.height i / 4 := by
  rw [hs.inradius_eq]
  have hv : s.volume = (3 : ℝ)⁻¹ * s.height i * (s.faceOpposite i).volume := by
    simpa using s.volume_eq i
  rw [hs.faceOpposite_volume_eq i 0] at hv
  have hf : (s.faceOpposite 0).volume ≠ 0 := (s.faceOpposite 0).volume_pos.ne'
  field_simp [hf]
  linarith

/-- The three bimedians of any $3$-simplex meet at their common midpoint, which equals the
centroid of the simplex. -/
theorem midpoint_bimedian_eq_centroid (s : Affine.Simplex ℝ P 3) :
    midpoint ℝ (midpoint ℝ (s.points 0) (s.points 1)) (midpoint ℝ (s.points 2) (s.points 3)) =
        s.centroid ∧
      midpoint ℝ (midpoint ℝ (s.points 0) (s.points 2))
          (midpoint ℝ (s.points 1) (s.points 3)) =
        s.centroid ∧
      midpoint ℝ (midpoint ℝ (s.points 0) (s.points 3))
          (midpoint ℝ (s.points 1) (s.points 2)) =
        s.centroid := by
  have hcent : ∀ a b c d : P,
      midpoint ℝ (midpoint ℝ a b) (midpoint ℝ c d) -ᵥ s.points 0 =
        (1 / 4 : ℝ) • (a -ᵥ s.points 0) + (1 / 4 : ℝ) • (b -ᵥ s.points 0) +
          (1 / 4 : ℝ) • (c -ᵥ s.points 0) + (1 / 4 : ℝ) • (d -ᵥ s.points 0) := by
    intro a b c d
    rw [midpoint_vsub, midpoint_vsub, midpoint_vsub, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, invOf_eq_inv]
    norm_num
    abel
  have hG : s.centroid -ᵥ s.points 0 =
      (1 / 4 : ℝ) • (s.points 0 -ᵥ s.points 0) +
        (1 / 4 : ℝ) • (s.points 1 -ᵥ s.points 0) +
        (1 / 4 : ℝ) • (s.points 2 -ᵥ s.points 0) +
        (1 / 4 : ℝ) • (s.points 3 -ᵥ s.points 0) := by
    rw [s.centroid_eq_smul_sum_vsub_vadd 0, vadd_vsub, Fin.sum_univ_four]
    simp only [Nat.cast_ofNat, smul_add, one_div]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;> apply eq_of_vsub_eq_zero <;>
    rw [← vsub_sub_vsub_cancel_right _ _ (s.points 0), hcent, hG] <;> abel

/-- The three bimedians of a disphenoid are mutually orthogonal. -/
theorem IsDisphenoid.bimedians_orthogonal {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid) :
    ⟪midpoint ℝ (s.points 0) (s.points 1) -ᵥ midpoint ℝ (s.points 2) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 2) -ᵥ
          midpoint ℝ (s.points 1) (s.points 3)⟫ = 0 ∧
      ⟪midpoint ℝ (s.points 0) (s.points 1) -ᵥ midpoint ℝ (s.points 2) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 3) -ᵥ
          midpoint ℝ (s.points 1) (s.points 2)⟫ = 0 ∧
      ⟪midpoint ℝ (s.points 0) (s.points 2) -ᵥ midpoint ℝ (s.points 1) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 3) -ᵥ
          midpoint ℝ (s.points 1) (s.points 2)⟫ = 0 := by
  rcases hs with ⟨h01, h02, h03⟩
  have h12 :
      ⟪midpoint ℝ (s.points 0) (s.points 1) -ᵥ midpoint ℝ (s.points 2) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 2) -ᵥ
          midpoint ℝ (s.points 1) (s.points 3)⟫ = 0 := by
    have h := (EuclideanGeometry.varignon_diagonals_orthogonal_iff
      (s.points 2) (s.points 3) (s.points 1) (s.points 0)).mpr
      (by rw [dist_comm (s.points 2), dist_comm (s.points 3), h03, dist_comm])
    rw [midpoint_comm (s.points 1) (s.points 0), midpoint_comm (s.points 3) (s.points 1),
      ← neg_vsub_eq_vsub_rev (midpoint ℝ (s.points 0) (s.points 2)),
      inner_neg_right, neg_eq_zero] at h
    exact h
  have h13 :
      ⟪midpoint ℝ (s.points 0) (s.points 1) -ᵥ midpoint ℝ (s.points 2) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 3) -ᵥ
          midpoint ℝ (s.points 1) (s.points 2)⟫ = 0 := by
    have h := (EuclideanGeometry.varignon_diagonals_orthogonal_iff
      (s.points 2) (s.points 3) (s.points 0) (s.points 1)).mpr
      (by rw [dist_comm (s.points 2), dist_comm (s.points 3), h02, dist_comm])
    rw [midpoint_comm (s.points 3) (s.points 0)] at h
    exact h
  have h23 :
      ⟪midpoint ℝ (s.points 0) (s.points 2) -ᵥ midpoint ℝ (s.points 1) (s.points 3),
        midpoint ℝ (s.points 0) (s.points 3) -ᵥ
          midpoint ℝ (s.points 1) (s.points 2)⟫ = 0 := by
    have h := (EuclideanGeometry.varignon_diagonals_orthogonal_iff
      (s.points 1) (s.points 3) (s.points 0) (s.points 2)).mpr
      (by rw [dist_comm (s.points 1), dist_comm (s.points 3), h01, dist_comm])
    rw [midpoint_comm (s.points 3) (s.points 0), midpoint_comm (s.points 2) (s.points 1)] at h
    exact h
  exact ⟨h12, h13, h23⟩

/-- In a disphenoid, the centroid coincides with the circumcenter. -/
theorem IsDisphenoid.centroid_eq_circumcenter {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid) :
    s.centroid = s.circumcenter := by
  let u : V := midpoint ℝ (s.points 0) (s.points 1) -ᵥ s.centroid
  let v : V := midpoint ℝ (s.points 0) (s.points 2) -ᵥ s.centroid
  let w : V := midpoint ℝ (s.points 0) (s.points 3) -ᵥ s.centroid
  obtain ⟨hm1, hm2, hm3⟩ := s.midpoint_bimedian_eq_centroid
  have hu2 : midpoint ℝ (s.points 0) (s.points 1) -ᵥ midpoint ℝ (s.points 2) (s.points 3) =
      (2 : ℝ) • u := by
    change _ = (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 1) -ᵥ s.centroid)
    rw [← hm1, left_vsub_midpoint, smul_smul, invOf_eq_inv]
    norm_num
  have hv2 : midpoint ℝ (s.points 0) (s.points 2) -ᵥ midpoint ℝ (s.points 1) (s.points 3) =
      (2 : ℝ) • v := by
    change _ = (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 2) -ᵥ s.centroid)
    rw [← hm2, left_vsub_midpoint, smul_smul, invOf_eq_inv]
    norm_num
  have hw2 : midpoint ℝ (s.points 0) (s.points 3) -ᵥ midpoint ℝ (s.points 1) (s.points 2) =
      (2 : ℝ) • w := by
    change _ = (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 3) -ᵥ s.centroid)
    rw [← hm3, left_vsub_midpoint, smul_smul, invOf_eq_inv]
    norm_num
  obtain ⟨huv2, huw2, hvw2⟩ := hs.bimedians_orthogonal
  rw [hu2, hv2, real_inner_smul_left, real_inner_smul_right] at huv2
  rw [hu2, hw2, real_inner_smul_left, real_inner_smul_right] at huw2
  rw [hv2, hw2, real_inner_smul_left, real_inner_smul_right] at hvw2
  have huv : ⟪u, v⟫ = 0 := by linarith
  have huw : ⟪u, w⟫ = 0 := by linarith
  have hvw : ⟪v, w⟫ = 0 := by linarith
  have hsum_vsub : (s.points 0 -ᵥ s.centroid) + (s.points 1 -ᵥ s.centroid) +
      (s.points 2 -ᵥ s.centroid) + (s.points 3 -ᵥ s.centroid) = 0 := by
    have h4 : ∑ i : Fin 4, (s.points i -ᵥ s.centroid) = 0 := by
      have hc := s.centroid_eq_smul_sum_vsub_vadd 0
      have h0 : s.centroid -ᵥ s.points 0 = (4 : ℝ)⁻¹ •
          ((s.points 0 -ᵥ s.points 0) + (s.points 1 -ᵥ s.points 0) +
            (s.points 2 -ᵥ s.points 0) + (s.points 3 -ᵥ s.points 0)) := by
        rw [hc, vadd_vsub, Fin.sum_univ_four]
        norm_num
      have hsum0 : (4 : ℝ) • (s.centroid -ᵥ s.points 0) =
          (s.points 0 -ᵥ s.points 0) + (s.points 1 -ᵥ s.points 0) +
            (s.points 2 -ᵥ s.points 0) + (s.points 3 -ᵥ s.points 0) := by
        rw [h0, smul_smul]
        norm_num
      have hsub : ∀ i : Fin 4, s.points i -ᵥ s.centroid =
          (s.points i -ᵥ s.points 0) - (s.centroid -ᵥ s.points 0) := fun i ↦ by
        rw [vsub_sub_vsub_cancel_right]
      rw [Fin.sum_univ_four, hsub 0, hsub 1, hsub 2, hsub 3]
      have h4_eq : (4 : ℝ) • (s.centroid -ᵥ s.points 0) =
          (s.centroid -ᵥ s.points 0) + (s.centroid -ᵥ s.points 0) +
            (s.centroid -ᵥ s.points 0) + (s.centroid -ᵥ s.points 0) := by
        rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
      rw [h4_eq] at hsum0
      have hrearr :
          ((s.points 0 -ᵥ s.points 0) - (s.centroid -ᵥ s.points 0)) +
            ((s.points 1 -ᵥ s.points 0) - (s.centroid -ᵥ s.points 0)) +
            ((s.points 2 -ᵥ s.points 0) - (s.centroid -ᵥ s.points 0)) +
            ((s.points 3 -ᵥ s.points 0) - (s.centroid -ᵥ s.points 0)) =
          ((s.points 0 -ᵥ s.points 0) + (s.points 1 -ᵥ s.points 0) +
            (s.points 2 -ᵥ s.points 0) + (s.points 3 -ᵥ s.points 0)) -
          ((s.centroid -ᵥ s.points 0) + (s.centroid -ᵥ s.points 0) +
            (s.centroid -ᵥ s.points 0) + (s.centroid -ᵥ s.points 0)) := by
        abel
      rw [hrearr, hsum0, sub_self]
    rw [Fin.sum_univ_four] at h4
    exact h4
  have hu_eq : (2 : ℝ) • u = (s.points 0 -ᵥ s.centroid) + (s.points 1 -ᵥ s.centroid) := by
    change (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 1) -ᵥ s.centroid) = _
    rw [midpoint_vsub, smul_add, smul_smul, smul_smul, invOf_eq_inv]
    norm_num
  have hv_eq : (2 : ℝ) • v = (s.points 0 -ᵥ s.centroid) + (s.points 2 -ᵥ s.centroid) := by
    change (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 2) -ᵥ s.centroid) = _
    rw [midpoint_vsub, smul_add, smul_smul, smul_smul, invOf_eq_inv]
    norm_num
  have hw_eq : (2 : ℝ) • w = (s.points 0 -ᵥ s.centroid) + (s.points 3 -ᵥ s.centroid) := by
    change (2 : ℝ) • (midpoint ℝ (s.points 0) (s.points 3) -ᵥ s.centroid) = _
    rw [midpoint_vsub, smul_add, smul_smul, smul_smul, invOf_eq_inv]
    norm_num
  have hp0 : s.points 0 -ᵥ s.centroid = u + v + w := by
    apply smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • (s.points 0 -ᵥ s.centroid) = (2 : ℝ) • (u + v + w)
    rw [smul_add, smul_add, hu_eq, hv_eq, hw_eq]
    have hadd : ((s.points 0 -ᵥ s.centroid) + (s.points 1 -ᵥ s.centroid)) +
        ((s.points 0 -ᵥ s.centroid) + (s.points 2 -ᵥ s.centroid)) +
        ((s.points 0 -ᵥ s.centroid) + (s.points 3 -ᵥ s.centroid)) =
        (2 : ℝ) • (s.points 0 -ᵥ s.centroid) +
          ((s.points 0 -ᵥ s.centroid) + (s.points 1 -ᵥ s.centroid) +
            (s.points 2 -ᵥ s.centroid) + (s.points 3 -ᵥ s.centroid)) := by
      rw [two_smul]
      abel
    rw [hadd, hsum_vsub, add_zero]
  have hp1 : s.points 1 -ᵥ s.centroid = u - v - w := by
    have h : u + v + w + (s.points 1 -ᵥ s.centroid) = u + u := by
      rw [← hp0, ← hu_eq, two_smul]
    calc
      s.points 1 -ᵥ s.centroid = (u + v + w + (s.points 1 -ᵥ s.centroid)) - (u + v + w) := by
        abel
      _ = (u + u) - (u + v + w) := by rw [h]
      _ = u - v - w := by abel
  have hp2 : s.points 2 -ᵥ s.centroid = -u + v - w := by
    have h : u + v + w + (s.points 2 -ᵥ s.centroid) = v + v := by
      rw [← hp0, ← hv_eq, two_smul]
    calc
      s.points 2 -ᵥ s.centroid = (u + v + w + (s.points 2 -ᵥ s.centroid)) - (u + v + w) := by
        abel
      _ = (v + v) - (u + v + w) := by rw [h]
      _ = -u + v - w := by abel
  have hp3 : s.points 3 -ᵥ s.centroid = -u - v + w := by
    have h : u + v + w + (s.points 3 -ᵥ s.centroid) = w + w := by
      rw [← hp0, ← hw_eq, two_smul]
    calc
      s.points 3 -ᵥ s.centroid = (u + v + w + (s.points 3 -ᵥ s.centroid)) - (u + v + w) := by
        abel
      _ = (w + w) - (u + v + w) := by rw [h]
      _ = -u - v + w := by abel
  have hnorm_sign :
      ∀ (ε₁ ε₂ ε₃ : ℝ), ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ε₃ ^ 2 = 1 →
        ‖ε₁ • u + ε₂ • v + ε₃ • w‖ ^ 2 =
          ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    intro ε₁ ε₂ ε₃ hε₁ hε₂ hε₃
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
    have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
    have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact hvw
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huv, huw, hvw, hvu, hwu, hwv, mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination ‖u‖ ^ 2 * hε₁ + ‖v‖ ^ 2 * hε₂ + ‖w‖ ^ 2 * hε₃
  refine s.eq_circumcenter_of_dist_eq s.centroid_mem_affineSpan
    (r := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2)) fun i ↦ ?_
  have hsq : dist (s.points i) s.centroid ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [dist_eq_norm_vsub V]
    fin_cases i
    · change ‖s.points 0 -ᵥ s.centroid‖ ^ 2 = _
      rw [hp0]
      simpa using hnorm_sign 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    · change ‖s.points 1 -ᵥ s.centroid‖ ^ 2 = _
      rw [hp1]
      have hrewrite : u - v - w = (1 : ℝ) • u + (-1 : ℝ) • v + (-1 : ℝ) • w := by
        simp [sub_eq_add_neg]
      rw [hrewrite]
      exact hnorm_sign 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
    · change ‖s.points 2 -ᵥ s.centroid‖ ^ 2 = _
      rw [hp2]
      have hrewrite : -u + v - w = (-1 : ℝ) • u + (1 : ℝ) • v + (-1 : ℝ) • w := by
        simp [sub_eq_add_neg]
      rw [hrewrite]
      exact hnorm_sign (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
    · change ‖s.points 3 -ᵥ s.centroid‖ ^ 2 = _
      rw [hp3]
      have hrewrite : -u - v + w = (-1 : ℝ) • u + (-1 : ℝ) • v + (1 : ℝ) • w := by
        simp [sub_eq_add_neg]
      rw [hrewrite]
      exact hnorm_sign (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    (hsq.trans (Real.sq_sqrt (by positivity)).symm)

/-- In a disphenoid, the centroid coincides with the incenter. -/
theorem IsDisphenoid.centroid_eq_incenter {s : Affine.Simplex ℝ P 3} (hs : s.IsDisphenoid) :
    s.centroid = s.incenter := by
  rw [centroid_eq_affineCombination, incenter_eq_affineCombination]
  congr 1
  ext i
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, excenterWeights,
    Pi.smul_apply, smul_eq_mul, excenterWeightsUnnorm_empty_apply]
  have hsum : ∑ j : Fin 4, s.excenterWeightsUnnorm ∅ j = 4 * (s.height 0)⁻¹ := by
    simp_rw [excenterWeightsUnnorm_empty_apply, hs.height_eq _ 0, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum, hs.height_eq i 0, mul_inv, inv_inv, mul_assoc,
    mul_inv_cancel₀ (s.height_pos 0).ne', mul_one]
  norm_num

/-- In a disphenoid in $\mathbb{R}^3$, opposite dihedral angles are equal. -/
theorem IsDisphenoid.dihedralAngle_opposite_eq
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : s.IsDisphenoid) :
    s.dihedralAngle 0 1 = s.dihedralAngle 2 3 ∧
      s.dihedralAngle 0 2 = s.dihedralAngle 1 3 ∧
      s.dihedralAngle 0 3 = s.dihedralAngle 1 2 := by
  rcases hs with ⟨h01, h02, h03⟩
  have hsym : ∀ e : Fin 4 ≃ Fin 4,
      (∀ i j : Fin 4, dist (s.points i) (s.points j) = dist (s.points (e i)) (s.points (e j))) →
      ∀ i j : Fin 4, s.dihedralAngle i j = s.dihedralAngle (e i) (e j) := by
    intro e he i j
    obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
      s.points (s.points ∘ e) he
    have hmap_eq : s.map f.toAffineIsometry.toAffineMap f.injective = s.reindex e.symm := by
      ext k : 1
      change f (s.points k) = s.points (e k)
      exact hf k
    have hd := s.dihedralAngle_map f.toAffineIsometry i j
    rw [hmap_eq, s.dihedralAngle_reindex e.symm i j, Equiv.symm_symm] at hd
    exact hd.symm
  let σ₁ : Fin 4 ≃ Fin 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  let σ₂ : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hσ₁_eval : σ₁ 0 = 1 ∧ σ₁ 1 = 0 ∧ σ₁ 2 = 3 ∧ σ₁ 3 = 2 := by decide
  have hσ₂_eval : σ₂ 0 = 2 ∧ σ₂ 1 = 3 ∧ σ₂ 2 = 0 ∧ σ₂ 3 = 1 := by decide
  have hσ₁ : ∀ i j : Fin 4,
      dist (s.points i) (s.points j) = dist (s.points (σ₁ i)) (s.points (σ₁ j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hσ₁_eval, dist_self] <;>
      grind [dist_comm]
  have hσ₂ : ∀ i j : Fin 4,
      dist (s.points i) (s.points j) = dist (s.points (σ₂ i)) (s.points (σ₂ j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hσ₂_eval, dist_self] <;>
      grind [dist_comm]
  refine ⟨?_, ?_, ?_⟩
  · have h := hsym σ₂ hσ₂ 0 1
    rwa [hσ₂_eval.1, hσ₂_eval.2.1] at h
  · have h := hsym σ₁ hσ₁ 0 2
    rwa [hσ₁_eval.1, hσ₁_eval.2.2.1] at h
  · have h := hsym σ₁ hσ₁ 0 3
    rwa [hσ₁_eval.1, hσ₁_eval.2.2.2] at h

end Disphenoid

end Affine.Simplex

/-! ### Explicit three-dimensional disphenoid and non-disphenoid witnesses -/

namespace EuclideanGeometry

/-- Vertices $(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)$ of the regular tetrahedron in
$\mathbb{R}^3$. -/
noncomputable def regularTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

/-- Definitional unfolding of `EuclideanGeometry.regularTetrahedronVertices`. -/
theorem regularTetrahedronVertices_def :
    regularTetrahedronVertices =
      ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]] :=
  rfl

/-- Evaluation of `regularTetrahedronVertices` at index `0`. -/
@[simp, grind =]
theorem regularTetrahedronVertices_zero : regularTetrahedronVertices 0 = !₂[1, 1, 1] := rfl

/-- Evaluation of `regularTetrahedronVertices` at index `1`. -/
@[simp, grind =]
theorem regularTetrahedronVertices_one : regularTetrahedronVertices 1 = !₂[1, -1, -1] := rfl

/-- Evaluation of `regularTetrahedronVertices` at index `2`. -/
@[simp, grind =]
theorem regularTetrahedronVertices_two : regularTetrahedronVertices 2 = !₂[-1, 1, -1] := rfl

/-- Evaluation of `regularTetrahedronVertices` at index `3`. -/
@[simp, grind =]
theorem regularTetrahedronVertices_three : regularTetrahedronVertices 3 = !₂[-1, -1, 1] := rfl

/-- The four regular tetrahedron vertices in $\mathbb{R}^3$ are affinely independent. -/
theorem affineIndependent_regularTetrahedronVertices :
    AffineIndependent ℝ regularTetrahedronVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (regularTetrahedronVertices x -ᵥ regularTetrahedronVertices 0) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : -2 * g ⟨2, by decide⟩ - 2 * g ⟨3, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, regularTetrahedronVertices_zero, regularTetrahedronVertices_one,
      regularTetrahedronVertices_two, regularTetrahedronVertices_three, Matrix.cons_val_zero]
      at this
    linarith
  have hc1 : -2 * g ⟨1, by decide⟩ - 2 * g ⟨3, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, regularTetrahedronVertices_zero, regularTetrahedronVertices_one,
      regularTetrahedronVertices_two, regularTetrahedronVertices_three, Matrix.cons_val_one,
      Matrix.cons_val_zero] at this
    linarith
  have hc2 : -2 * g ⟨1, by decide⟩ - 2 * g ⟨2, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, regularTetrahedronVertices_zero, regularTetrahedronVertices_one,
      regularTetrahedronVertices_two, regularTetrahedronVertices_three, Matrix.cons_val_two] at this
    change g ⟨1, _⟩ * (-1 - 1) + (g ⟨2, _⟩ * (-1 - 1) + g ⟨3, _⟩ * (1 - 1)) = 0 at this
    linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · change g ⟨1, _⟩ = 0; linarith
  · change g ⟨2, _⟩ = 0; linarith
  · change g ⟨3, _⟩ = 0; linarith

/-- The regular tetrahedron in $\mathbb{R}^3$ on vertices
$(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)$. -/
noncomputable def regularTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨regularTetrahedronVertices, affineIndependent_regularTetrahedronVertices⟩

/-- Definitional unfolding of `EuclideanGeometry.regularTetrahedron`. -/
theorem regularTetrahedron_def :
    regularTetrahedron =
      ⟨regularTetrahedronVertices, affineIndependent_regularTetrahedronVertices⟩ :=
  rfl

/-- The vertex family of `regularTetrahedron` is `regularTetrahedronVertices`. -/
@[simp, grind =]
theorem regularTetrahedron_points :
    regularTetrahedron.points = regularTetrahedronVertices :=
  rfl

private lemma dist_regularTetrahedron_eq {i j : Fin 4} (hij : i ≠ j) :
    dist (regularTetrahedron.points i) (regularTetrahedron.points j) = 2 * Real.sqrt 2 := by
  have hsq : dist (regularTetrahedron.points i) (regularTetrahedron.points j) ^ 2 =
      (2 * Real.sqrt 2) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hvec : ∀ a b : Fin 3 → ℝ,
        dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ^ 2 =
          (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := fun _ _ ↦ by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp [Real.dist_eq, sq_abs]
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      change dist (WithLp.toLp 2 _) (WithLp.toLp 2 _) ^ 2 = _
      rw [hvec, mul_pow, h2]
      norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- The regular tetrahedron in $\mathbb{R}^3$ is a disphenoid. -/
theorem isDisphenoid_regularTetrahedron : regularTetrahedron.IsDisphenoid := by
  rw [Affine.Simplex.isDisphenoid_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [dist_regularTetrahedron_eq (by decide), dist_regularTetrahedron_eq (by decide)]

private lemma height_regularTetrahedron_zero :
    regularTetrahedron.height 0 = 4 / Real.sqrt 3 := by
  let q : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 3, -1 / 3, -1 / 3]
  have hq_mem : q ∈ affineSpan ℝ (Set.range (regularTetrahedron.faceOpposite 0).points) := by
    have hw : ∑ j : Fin 3, ((3 : ℝ)⁻¹) = 1 := by norm_num
    have hcomb : Finset.univ.affineCombination ℝ (regularTetrahedron.faceOpposite 0).points
        (fun _ ↦ (3 : ℝ)⁻¹) = q := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      ext c
      fin_cases c <;>
        simp [q, Fin.sum_univ_three, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
          Fin.succAbove] <;>
        norm_num
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw _
  have hq_orth : regularTetrahedron.points 0 -ᵥ q ∈
      (affineSpan ℝ (Set.range (regularTetrahedron.faceOpposite 0).points)).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ (0 : Fin 3),
      Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, _⟫ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases j <;>
      simp [q, vsub_eq_sub, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove] <;>
      norm_num
  have hfoot : regularTetrahedron.altitudeFoot 0 = q := by
    rw [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
      coe_orthogonalProjection_eq_iff_mem]
    exact ⟨hq_mem, hq_orth⟩
  rw [Affine.Simplex.height, hfoot]
  have hsq : dist (regularTetrahedron.points 0) q ^ 2 = (4 / Real.sqrt 3) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    simp only [q, regularTetrahedron_points, regularTetrahedronVertices_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.dist_eq]
    rw [div_pow, h3]
    norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- The regular tetrahedron on $(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)$ has volume $8/3$. -/
theorem volume_regularTetrahedron : regularTetrahedron.volume = 8 / 3 := by
  have hv :
      regularTetrahedron.volume =
        (3 : ℝ)⁻¹ * regularTetrahedron.height 0 *
          (regularTetrahedron.faceOpposite 0).volume := by
    simpa using regularTetrahedron.volume_eq 0
  let face0 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
    regularTetrahedron.faceOpposite 0
  have hface_eq : face0.Equilateral := by
    refine ⟨2 * Real.sqrt 2, fun i j hij ↦ ?_⟩
    simp only [face0, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    exact dist_regularTetrahedron_eq (Fin.succAbove_right_injective.ne hij)
  have hface_vol : face0.volume = 2 * Real.sqrt 3 := by
    have htri := face0.volume_eq_mul_sin
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
    rw [hface_eq.angle_eq_pi_div_three (by decide) (by decide) (by decide),
      Real.sin_pi_div_three] at htri
    simp only [face0, Affine.Simplex.faceOpposite_point_eq_point_succAbove] at htri
    rw [dist_regularTetrahedron_eq (by decide), dist_regularTetrahedron_eq (by decide)] at htri
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    calc
      face0.volume
        = 2⁻¹ * (2 * Real.sqrt 2) * (2 * Real.sqrt 2) * (Real.sqrt 3 / 2) := htri
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 3 := by ring
      _ = 2 * Real.sqrt 3 := by rw [h2]
  rw [hv, height_regularTetrahedron_zero]
  change (3 : ℝ)⁻¹ * (4 / Real.sqrt 3) * face0.volume = 8 / 3
  rw [hface_vol]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]
  norm_num

/-- The regular tetrahedron on $(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)$ has inradius
$1 / \sqrt{3}$. -/
theorem inradius_regularTetrahedron : regularTetrahedron.inradius = 1 / Real.sqrt 3 := by
  rw [isDisphenoid_regularTetrahedron.inradius_eq_height_div_four 0,
    height_regularTetrahedron_zero]
  ring

/-- Vertices $(0,0,0), (1,0,0), (0,1,0), (0,0,1)$ of the orthogonal corner tetrahedron in
$\mathbb{R}^3$. -/
noncomputable def orthogonalCornerTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- Definitional unfolding of `EuclideanGeometry.orthogonalCornerTetrahedronVertices`. -/
theorem orthogonalCornerTetrahedronVertices_def :
    orthogonalCornerTetrahedronVertices =
      ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] :=
  rfl

/-- Evaluation of `orthogonalCornerTetrahedronVertices` at index `0`. -/
@[simp, grind =]
theorem orthogonalCornerTetrahedronVertices_zero :
    orthogonalCornerTetrahedronVertices 0 = !₂[0, 0, 0] := rfl

/-- Evaluation of `orthogonalCornerTetrahedronVertices` at index `1`. -/
@[simp, grind =]
theorem orthogonalCornerTetrahedronVertices_one :
    orthogonalCornerTetrahedronVertices 1 = !₂[1, 0, 0] := rfl

/-- Evaluation of `orthogonalCornerTetrahedronVertices` at index `2`. -/
@[simp, grind =]
theorem orthogonalCornerTetrahedronVertices_two :
    orthogonalCornerTetrahedronVertices 2 = !₂[0, 1, 0] := rfl

/-- Evaluation of `orthogonalCornerTetrahedronVertices` at index `3`. -/
@[simp, grind =]
theorem orthogonalCornerTetrahedronVertices_three :
    orthogonalCornerTetrahedronVertices 3 = !₂[0, 0, 1] := rfl

/-- The four orthogonal corner tetrahedron vertices in $\mathbb{R}^3$ are affinely independent. -/
theorem affineIndependent_orthogonalCornerTetrahedronVertices :
    AffineIndependent ℝ orthogonalCornerTetrahedronVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (orthogonalCornerTetrahedronVertices x -ᵥ orthogonalCornerTetrahedronVertices 0) = 0
    at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have hc1 : g ⟨2, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have hc2 : g ⟨3, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hc0
  · exact hc1
  · exact hc2

/-- The orthogonal corner tetrahedron in $\mathbb{R}^3$ on vertices
$(0,0,0), (1,0,0), (0,1,0), (0,0,1)$. -/
noncomputable def orthogonalCornerTetrahedron :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨orthogonalCornerTetrahedronVertices, affineIndependent_orthogonalCornerTetrahedronVertices⟩

/-- Definitional unfolding of `EuclideanGeometry.orthogonalCornerTetrahedron`. -/
theorem orthogonalCornerTetrahedron_def :
    orthogonalCornerTetrahedron =
      ⟨orthogonalCornerTetrahedronVertices,
        affineIndependent_orthogonalCornerTetrahedronVertices⟩ :=
  rfl

/-- The vertex family of `orthogonalCornerTetrahedron` is
`orthogonalCornerTetrahedronVertices`. -/
@[simp, grind =]
theorem orthogonalCornerTetrahedron_points :
    orthogonalCornerTetrahedron.points = orthogonalCornerTetrahedronVertices :=
  rfl

/-- The orthogonal corner tetrahedron on $(0,0,0), (1,0,0), (0,1,0), (0,0,1)$ is not a
disphenoid. -/
theorem not_isDisphenoid_orthogonalCornerTetrahedron :
    ¬ orthogonalCornerTetrahedron.IsDisphenoid := by
  rw [Affine.Simplex.isDisphenoid_iff]
  rintro ⟨h01, _, _⟩
  have hsq :
      dist (orthogonalCornerTetrahedron.points 0) (orthogonalCornerTetrahedron.points 1) ^ 2 =
        dist (orthogonalCornerTetrahedron.points 2) (orthogonalCornerTetrahedron.points 3) ^ 2 :=
    congrArg (· ^ 2) h01
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three] at hsq
  norm_num [Real.dist_eq] at hsq

/-- Nontrivial positive and negative witnesses for `Affine.Simplex.IsDisphenoid` on
$3$-simplices in $\mathbb{R}^3$. -/
theorem exists_isDisphenoid_and_not_isDisphenoid_euclideanFinThree :
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3, s.IsDisphenoid) ∧
      (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3, ¬ s.IsDisphenoid) :=
  ⟨⟨regularTetrahedron, isDisphenoid_regularTetrahedron⟩,
   ⟨orthogonalCornerTetrahedron, not_isDisphenoid_orthogonalCornerTetrahedron⟩⟩

end EuclideanGeometry
