/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/SelfIntersection.lean`.
Modified for Lean Pool: module paths and the namespace `FlexibleDihedralAngles`. -/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, Evgenii Volokitin, "A
   flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral
   angles change during a flex", arXiv:2406.14147 (v2), https://arxiv.org/abs/2406.14147v2, DOI:
   https://doi.org/10.1134/S003744662406003X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import LeanPool.FlexibleDihedralAngles.Combinatorics
public import LeanPool.FlexibleDihedralAngles.Coordinates
public import LeanPool.FlexibleDihedralAngles.PolyhedralSurface

/-!
# Symmetry Equivariance, Oriented Volumes, and Self-Intersection Criteria

Symmetry equivariance of the vertex placements of $\mathscr{M}$ and $\mathscr{P}$ under $L$ and
$K$, oriented tetrahedron volumes and determinant formulas, segment-triangle intersection criteria,
and face-edge to face-face self-intersection reduction from `arXiv:2406.14147v2`, proved under
standard Lean axioms.

## Main declarations

- **Symmetry equivariance and invariance**: `rotL_modSteffenPos`, `rotK_polyPPos`,
  `rotL_polyPPos`, `lemma2_modSteffen_rotL_invariant`, `rotK_polyP_invariant`,
  `rotL_polyP_invariant`.
- **Oriented tetrahedron volumes**: `sixVol`, `orientedVolume`, `orientedVolume_eq_det_three`,
  `orientedVolume_eq_det_four`, `sixVol_rotK`, `sixVol_rotL`, `sixVol_swap23`,
  `sixVol_linear_fourth`, `sixVol_self_first`, `sixVol_self_second`, `sixVol_self_third`,
  `sixVol_ne_zero_iff_affineIndependent`, `affineIndependent_three_of_sixVol_ne_zero`,
  `sixVol_perm3_sign_eq`.
- **Segment-triangle and face-face criteria**: `disjoint_convexHull_of_sixVol_mul_pos`,
  `disjoint_convexHull_of_sixVol_opp_sign`, `nonempty_inter_convexHull_of_sixVol_same_sign`,
  `inter_convexHull_subset_singleton_of_sixVol_ne_zero`, `convexHull_inter_subset_of_edge_checks`.
- **Open determinant-sign certification and open stability**: `IsStep34Certified`,
  `isStep34Certified_iff`, `hasNoSelfIntersections_of_isStep34Certified`,
  `continuous_sixVol_eval`, `eventually_isStep34Certified`, `affineIndependent_finset_of_triple`,
  `eventually_hasNoSelfIntersections`.

## Source correspondence

- Formalized version: `arXiv:2406.14147v2`.
- `alex_volok_eng.tex`:
  - Lemma 2: `rotL_modSteffenPos`, `lemma2_modSteffen_rotL_invariant`.
  - Section 5, Equations `(2)`--`(4)` (`\label{eq2}`--`\label{eq4}`):
    `orientedVolume_eq_det_three`, `orientedVolume_eq_det_four`,
    `disjoint_convexHull_of_sixVol_mul_pos`, `disjoint_convexHull_of_sixVol_opp_sign`,
    `nonempty_inter_convexHull_of_sixVol_same_sign`,
    `inter_convexHull_subset_singleton_of_sixVol_ne_zero`,
    `convexHull_inter_subset_of_edge_checks`.
  - Section 7 open stability framework: `eventually_isStep34Certified`,
    `eventually_hasNoSelfIntersections`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set

namespace FlexibleDihedralAngles

/-! ### 1. Symmetry Equivariance and Invariance of $\mathscr{M}$ and $\mathscr{P}$ -/

section SymmetryInvariance

/-- Applying the half-turn `rotL` to the vertex `v` of $\mathscr{M}$ agrees with the vertex
permutation `modSteffenLIdx`. -/
@[simp, grind =]
theorem rotL_modSteffenPos (v : Fin 9) :
    rotL (modSteffenPos v) = modSteffenPos (modSteffenLIdx v) := by
  have h : ∀ w : Fin 9, ∃ u : Fin 9, modSteffenLIdx w = u ∧
      rotL (modSteffenPos w) = modSteffenPos u := by
    intro w
    fin_cases w <;>
      first
      | exact ⟨0, rfl, by simp⟩ | exact ⟨1, rfl, by simp⟩ | exact ⟨2, rfl, by simp⟩
      | exact ⟨3, rfl, by simp⟩ | exact ⟨4, rfl, by simp⟩ | exact ⟨5, rfl, by simp⟩
      | exact ⟨6, rfl, by simp⟩ | exact ⟨7, rfl, by simp⟩ | exact ⟨8, rfl, by simp⟩
  obtain ⟨u, hu, heq⟩ := h v
  rw [hu, heq]

/-- Applying the $90^\circ$ rotation `rotK` to the vertex `v` of $\mathscr{P}$ agrees with the
vertex permutation `rotKIdx`. -/
@[simp, grind =]
theorem rotK_polyPPos (v : Fin 26) :
    rotK (polyPPos v) = polyPPos (rotKIdx v) := by
  have h : ∀ w : Fin 26, ∃ u : Fin 26, rotKIdx w = u ∧
      rotK (polyPPos w) = polyPPos u := by
    intro w
    fin_cases w <;>
      first
      | exact ⟨0, rfl, by simp⟩ | exact ⟨1, rfl, by simp⟩ | exact ⟨2, rfl, by simp⟩
      | exact ⟨3, rfl, by simp⟩ | exact ⟨4, rfl, by simp⟩ | exact ⟨5, rfl, by simp⟩
      | exact ⟨6, rfl, by simp⟩ | exact ⟨7, rfl, by simp⟩ | exact ⟨8, rfl, by simp⟩
      | exact ⟨9, rfl, by simp⟩ | exact ⟨10, rfl, by simp⟩ | exact ⟨11, rfl, by simp⟩
      | exact ⟨12, rfl, by simp⟩ | exact ⟨13, rfl, by simp⟩ | exact ⟨14, rfl, by simp⟩
      | exact ⟨15, rfl, by simp⟩ | exact ⟨16, rfl, by simp⟩ | exact ⟨17, rfl, by simp⟩
      | exact ⟨18, rfl, by simp⟩ | exact ⟨19, rfl, by simp⟩ | exact ⟨20, rfl, by simp⟩
      | exact ⟨21, rfl, by simp⟩ | exact ⟨22, rfl, by simp⟩ | exact ⟨23, rfl, by simp⟩
      | exact ⟨24, rfl, by simp⟩ | exact ⟨25, rfl, by simp⟩
  obtain ⟨u, hu, heq⟩ := h v
  rw [hu, heq]

/-- Applying the half-turn `rotL` to the vertex `v` of $\mathscr{P}$ agrees with the vertex
permutation `rotLIdx`. -/
@[simp, grind =]
theorem rotL_polyPPos (v : Fin 26) :
    rotL (polyPPos v) = polyPPos (rotLIdx v) := by
  have h : ∀ w : Fin 26, ∃ u : Fin 26, rotLIdx w = u ∧
      rotL (polyPPos w) = polyPPos u := by
    intro w
    fin_cases w <;>
      first
      | exact ⟨0, rfl, by simp⟩ | exact ⟨1, rfl, by simp⟩ | exact ⟨2, rfl, by simp⟩
      | exact ⟨3, rfl, by simp⟩ | exact ⟨4, rfl, by simp⟩ | exact ⟨5, rfl, by simp⟩
      | exact ⟨6, rfl, by simp⟩ | exact ⟨7, rfl, by simp⟩ | exact ⟨8, rfl, by simp⟩
      | exact ⟨9, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨10, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨11, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨12, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨13, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨14, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨15, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨16, rfl, by simp [rotL_rotK_pow_two]⟩
      | exact ⟨17, rfl, by simp [rotL_rotK_pow_two]⟩
      | exact ⟨18, rfl, by simp [rotL_rotK_pow_two]⟩
      | exact ⟨19, rfl, by simp [rotL_rotK_pow_two]⟩
      | exact ⟨20, rfl, by simp [rotL_rotK_pow_two]⟩
      | exact ⟨21, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨22, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨23, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨24, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
      | exact ⟨25, rfl, by simp [rotL_rotK, rotK_symm_eq_pow_three]⟩
  obtain ⟨u, hu, heq⟩ := h v
  rw [hu, heq]

/-- The realized modified Steffen polyhedron $\mathscr{M}$ is invariant as a point set under the
$180^\circ$ rotation $L(x, y, z) = (y, x, -z)$. -/
theorem lemma2_modSteffen_rotL_invariant :
    (rotL : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ''
      polyhedronSet modSteffenComplex modSteffenPos =
        polyhedronSet modSteffenComplex modSteffenPos :=
  image_polyhedronSet_of_equiv modSteffenComplex modSteffenPos modSteffenLIdx
    map_modSteffenComplex_modSteffenLIdx rotL rotL_modSteffenPos

/-- The realized polyhedron $\mathscr{P}$ is invariant as a point set under the $90^\circ$
rotation $K(x, y, z) = (-y, x, z)$. -/
theorem rotK_polyP_invariant :
    (rotK : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ''
      polyhedronSet polyPComplex polyPPos =
        polyhedronSet polyPComplex polyPPos :=
  image_polyhedronSet_of_equiv polyPComplex polyPPos rotKIdx
    map_polyPComplex_rotKIdx rotK rotK_polyPPos

/-- The realized polyhedron $\mathscr{P}$ is invariant as a point set under the $180^\circ$
rotation $L(x, y, z) = (y, x, -z)$. -/
theorem rotL_polyP_invariant :
    (rotL : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ''
      polyhedronSet polyPComplex polyPPos =
        polyhedronSet polyPComplex polyPPos :=
  image_polyhedronSet_of_equiv polyPComplex polyPPos rotLIdx
    map_polyPComplex_rotLIdx rotL rotL_polyPPos

end SymmetryInvariance

/-! ### 2. Oriented Tetrahedron Volume and Determinant Identities -/

section OrientedVolume

/-- Six times the signed oriented volume $\det(x_1 - x_0, x_2 - x_0, x_3 - x_0)$ of the
tetrahedron with vertices `x₀, x₁, x₂, x₃` in $\mathbb{R}^3$. -/
noncomputable def sixVol (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x₁ 0 - x₀ 0) * ((x₂ 1 - x₀ 1) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 1 - x₀ 1)) -
  (x₁ 1 - x₀ 1) * ((x₂ 0 - x₀ 0) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 0 - x₀ 0)) +
  (x₁ 2 - x₀ 2) * ((x₂ 0 - x₀ 0) * (x₃ 1 - x₀ 1) - (x₂ 1 - x₀ 1) * (x₃ 0 - x₀ 0))

/-- Definitional expansion of `sixVol`. -/
theorem sixVol_def (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₂ x₃ =
      (x₁ 0 - x₀ 0) * ((x₂ 1 - x₀ 1) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 1 - x₀ 1)) -
      (x₁ 1 - x₀ 1) * ((x₂ 0 - x₀ 0) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 0 - x₀ 0)) +
      (x₁ 2 - x₀ 2) * ((x₂ 0 - x₀ 0) * (x₃ 1 - x₀ 1) - (x₂ 1 - x₀ 1) * (x₃ 0 - x₀ 0)) :=
  rfl

/-- Signed oriented volume $V = \frac{1}{6}\mathrm{sixVol}(x_0, x_1, x_2, x_3)$ of the tetrahedron
with vertices `x₀, x₁, x₂, x₃` in $\mathbb{R}^3$. -/
noncomputable def orientedVolume (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sixVol x₀ x₁ x₂ x₃ / 6

/-- Definitional expansion of `orientedVolume` in terms of `sixVol`. -/
theorem orientedVolume_def (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    orientedVolume x₀ x₁ x₂ x₃ = sixVol x₀ x₁ x₂ x₃ / 6 :=
  rfl

private def diffMat3 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ x i.succ j - x 0 j

private def homMat4 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match j.1 with
    | 0 => 1
    | 1 => x i 0
    | 2 => x i 1
    | _ => x i 2

private lemma sixVol_eq_det_diffMat3 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (diffMat3 x).det = sixVol (x 0) (x 1) (x 2) (x 3) := by
  rw [Matrix.det_fin_three]
  simp only [diffMat3, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change (x 1 0 - x 0 0) * (x 2 1 - x 0 1) * (x 3 2 - x 0 2) -
    (x 1 0 - x 0 0) * (x 2 2 - x 0 2) * (x 3 1 - x 0 1) -
    (x 1 1 - x 0 1) * (x 2 0 - x 0 0) * (x 3 2 - x 0 2) +
    (x 1 1 - x 0 1) * (x 2 2 - x 0 2) * (x 3 0 - x 0 0) +
    (x 1 2 - x 0 2) * (x 2 0 - x 0 0) * (x 3 1 - x 0 1) -
    (x 1 2 - x 0 2) * (x 2 1 - x 0 1) * (x 3 0 - x 0 0) = sixVol (x 0) (x 1) (x 2) (x 3)
  rw [sixVol_def]
  ring

private lemma det_homMat4_eq_sixVol (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (homMat4 x).det = sixVol (x 0) (x 1) (x 2) (x 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [homMat4, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, neg_one_mul, Fin.val_two, pow_two, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h0 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have h1 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have h2 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have h3 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h4 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h5 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h6 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h7 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h8 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h9 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h10 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h11 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hs2, hv3, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  simp [sixVol_def]
  ring

/-- `orientedVolume` equals $(1/6)$ times the $3\times 3$ edge-difference determinant
$\det(x_1 - x_0, x_2 - x_0, x_3 - x_0)$. -/
theorem orientedVolume_eq_det_three (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    orientedVolume (x 0) (x 1) (x 2) (x 3) =
      (Matrix.of fun i j : Fin 3 ↦ x i.succ j - x 0 j).det / 6 := by
  rw [orientedVolume_def, ← sixVol_eq_det_diffMat3 x]
  rfl

/-- `orientedVolume` equals $(1/6)$ times the $4\times 4$ homogeneous determinant
$\det([1, x_i])$. -/
theorem orientedVolume_eq_det_four (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    orientedVolume (x 0) (x 1) (x 2) (x 3) =
      (Matrix.of fun i j : Fin 4 ↦ match j.1 with
        | 0 => 1
        | 1 => x i 0
        | 2 => x i 1
        | _ => x i 2).det / 6 := by
  rw [orientedVolume_def, ← det_homMat4_eq_sixVol x]
  rfl

/-- `sixVol` is invariant under the $90^\circ$ rotation `rotK`. -/
@[simp, grind =]
theorem sixVol_rotK (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol (rotK x₀) (rotK x₁) (rotK x₂) (rotK x₃) = sixVol x₀ x₁ x₂ x₃ := by
  simp only [sixVol_def, rotK_apply_zero, rotK_apply_one, rotK_apply_two]
  ring

/-- `sixVol` is invariant under the $180^\circ$ rotation `rotL`. -/
@[simp, grind =]
theorem sixVol_rotL (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol (rotL x₀) (rotL x₁) (rotL x₂) (rotL x₃) = sixVol x₀ x₁ x₂ x₃ := by
  simp only [sixVol_def, rotL_apply_zero, rotL_apply_one, rotL_apply_two]
  ring

/-- Antisymmetry of `sixVol` under swapping its last two arguments. -/
theorem sixVol_swap23 (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₃ x₂ = -sixVol x₀ x₁ x₂ x₃ := by
  simp only [sixVol_def]; ring

/-- Barycentric linearity of `sixVol` in its fourth argument. -/
theorem sixVol_linear_fourth (y₁ y₂ y₃ : EuclideanSpace ℝ (Fin 3))
    (a₁ a₂ a₃ : ℝ) (ha : a₁ + a₂ + a₃ = 1) (z₁ z₂ z₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol y₁ y₂ y₃ (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) =
      a₁ * sixVol y₁ y₂ y₃ z₁ + a₂ * sixVol y₁ y₂ y₃ z₂ + a₃ * sixVol y₁ y₂ y₃ z₃ := by
  have hz0 : y₁ 0 = (a₁ + a₂ + a₃) * y₁ 0 := by rw [ha, one_mul]
  have hz1 : y₁ 1 = (a₁ + a₂ + a₃) * y₁ 1 := by rw [ha, one_mul]
  have hz2 : y₁ 2 = (a₁ + a₂ + a₃) * y₁ 2 := by rw [ha, one_mul]
  have hp0 : (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) 0 = a₁ * z₁ 0 + a₂ * z₂ 0 + a₃ * z₃ 0 := by simp
  have hp1 : (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) 1 = a₁ * z₁ 1 + a₂ * z₂ 1 + a₃ * z₃ 1 := by simp
  have hp2 : (a₁ • z₁ + a₂ • z₂ + a₃ • z₃) 2 = a₁ * z₁ 2 + a₂ * z₂ 2 + a₃ * z₃ 2 := by simp
  rw [sixVol_def, sixVol_def, sixVol_def, sixVol_def, hp0, hp1, hp2, hz0, hz1, hz2]
  grind

/-- `sixVol` vanishes when its fourth vertex equals its first vertex. -/
theorem sixVol_self_first (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₂ x₀ = 0 := by
  rw [sixVol_def]; ring

/-- `sixVol` vanishes when its fourth vertex equals its second vertex. -/
theorem sixVol_self_second (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₂ x₁ = 0 := by
  rw [sixVol_def]; ring

/-- `sixVol` vanishes when its fourth vertex equals its third vertex. -/
theorem sixVol_self_third (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₂ x₂ = 0 := by
  rw [sixVol_def]; ring

private def fin4NeZeroEquiv' : {x : Fin 4 // x ≠ 0} ≃ Fin 3 where
  toFun x := ⟨x.1.val - 1, by omega⟩
  invFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  left_inv x := by
    ext; have hx := x.2; have hnz : x.1.val ≠ 0 := fun h ↦ hx (Fin.ext h); simp; omega
  right_inv i := by ext; simp

/-- Four points in $\mathbb{R}^3$ have nonzero `sixVol` if and only if they are affinely
independent. -/
theorem sixVol_ne_zero_iff_affineIndependent (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol x₀ x₁ x₂ x₃ ≠ 0 ↔ AffineIndependent ℝ ![x₀, x₁, x₂, x₃] := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![x₀, x₁, x₂, x₃]
  change sixVol (x 0) (x 1) (x 2) (x 3) ≠ 0 ↔ AffineIndependent ℝ x
  rw [← sixVol_eq_det_diffMat3 x, affineIndependent_iff_linearIndependent_vsub ℝ x 0]
  have hcomp : (fun i : {i : Fin 4 // i ≠ 0} ↦ x i -ᵥ x 0) =
      (fun i : Fin 3 ↦ x i.succ - x 0) ∘ fin4NeZeroEquiv' := by
    ext ⟨i, hi⟩ j
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  rw [hcomp, linearIndependent_equiv' fin4NeZeroEquiv' rfl]
  have hpi : LinearIndependent ℝ (fun i : Fin 3 ↦ x i.succ - x 0) ↔
      LinearIndependent ℝ (fun i j : Fin 3 ↦ (diffMat3 x) i j) := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h g hg
      apply h g
      ext j
      have hgj := congrFun hg j
      simpa [diffMat3] using hgj
    · intro h g hg
      apply h g
      ext j
      have hgj := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j) hg
      simpa [diffMat3] using hgj
  rw [hpi]
  constructor
  · exact Matrix.linearIndependent_rows_of_det_ne_zero
  · intro hli hdet
    obtain ⟨v, hvne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hcomb : ∑ i : Fin 3, v i • (fun j : Fin 3 ↦ (diffMat3 x) i j) = 0 := by
      ext j
      have hj := congrFun hv0 j
      simpa [Matrix.vecMul, dotProduct] using hj
    exact hvne (funext (Fintype.linearIndependent_iff.mp hli v hcomb))

/-- If `sixVol y₁ y₂ y₃ z ≠ 0`, then the triangle vertices `y₁, y₂, y₃` are affinely
independent. -/
theorem affineIndependent_three_of_sixVol_ne_zero {y₁ y₂ y₃ z : EuclideanSpace ℝ (Fin 3)}
    (h : sixVol y₁ y₂ y₃ z ≠ 0) :
    AffineIndependent ℝ ![y₁, y₂, y₃] := by
  have h4 := (sixVol_ne_zero_iff_affineIndependent y₁ y₂ y₃ z).mp h
  let f : Fin 3 ↪ Fin 4 :=
    ⟨Fin.castSucc, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
  have hcomp : (![y₁, y₂, y₃, z] ∘ f) = ![y₁, y₂, y₃] := by
    ext i j; fin_cases i <;> rfl
  rw [← hcomp]
  exact h4.comp_embedding f

end OrientedVolume

/-! ### 3. Section 5 Segment-Triangle Criteria and Face-Edge Reduction -/

section SegmentTriangle

private lemma mem_convexHull_triple_iff {y₁ y₂ y₃ p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ↔
      ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        a₁ • y₁ + a₂ • y₂ + a₃ • y₃ = p := by
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | ∃ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
      a₁ • y₁ + a₂ • y₂ + a₃ • y₃ = q}
  constructor
  · intro hp
    have hconv : Convex ℝ T := by
      rintro q₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, rfl⟩
        q₂ ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * b₁, u * a₂ + v * b₂, u * a₃ + v * b₃,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination u * hasum + v * hbsum + huv
      · module
    have hsub : ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ T := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hsub hconv hp
  · rintro ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, rfl⟩
    have hy1 : y₁ ∈ convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      subset_convexHull ℝ _ (by simp)
    have hy2 : y₂ ∈ convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      subset_convexHull ℝ _ (by simp)
    have hy3 : y₃ ∈ convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      subset_convexHull ℝ _ (by simp)
    have hsum3 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = 1 := by
      rw [Fin.sum_univ_three]; exact hsum
    have hmem :=
      (convex_convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3)))).centerMass_mem
        (t := (Finset.univ : Finset (Fin 3))) (w := ![a₁, a₂, a₃]) (z := ![y₁, y₂, y₃])
        (fun i _ ↦ by fin_cases i <;> simpa) (by rw [hsum3]; exact zero_lt_one)
        (fun i _ ↦ by fin_cases i <;> simpa)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum3, Fin.sum_univ_three] at hmem
    simpa [add_assoc] using hmem

private lemma mem_convexHull_pair_iff {z₁ z₂ q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) ↔
      ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₁ + b₂ = 1 ∧ b₁ • z₁ + b₂ • z₂ = q := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
    simp
  · rintro ⟨b₁, b₂, hb₁, hb₂, hsum, rfl⟩
    refine ⟨b₂, ⟨hb₂, by linarith⟩, ?_⟩
    have hb1 : b₁ = 1 - b₂ := by linarith
    rw [hb1]

/-- Same-sign disjointness: if `d₁ = sixVol y₁ y₂ y₃ z₁` and `d₂ = sixVol y₁ y₂ y₃ z₂` satisfy
`0 < d₁ * d₂`, then the closed triangle `{y₁, y₂, y₃}` and the closed segment `{z₁, z₂}` are
disjoint. -/
theorem disjoint_convexHull_of_sixVol_mul_pos {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (hd : 0 < sixVol y₁ y₂ y₃ z₁ * sixVol y₁ y₂ y₃ z₂) :
    convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_tri, hx_seg⟩
  obtain ⟨a₁, a₂, a₃, -, -, -, hasum, hxa⟩ := mem_convexHull_triple_iff.mp hx_tri
  obtain ⟨b₁, b₂, hb₁, hb₂, hbsum, hxb⟩ := mem_convexHull_pair_iff.mp hx_seg
  have hv_tri : sixVol y₁ y₂ y₃ x = 0 := by
    rw [← hxa, sixVol_linear_fourth y₁ y₂ y₃ a₁ a₂ a₃ hasum y₁ y₂ y₃,
      sixVol_self_first, sixVol_self_second, sixVol_self_third]
    ring
  have hv_seg : sixVol y₁ y₂ y₃ x =
      b₁ * sixVol y₁ y₂ y₃ z₁ + b₂ * sixVol y₁ y₂ y₃ z₂ := by
    have heq : x = b₁ • z₁ + b₂ • z₂ + (0 : ℝ) • z₂ := by rw [← hxb]; simp
    rw [heq, sixVol_linear_fourth y₁ y₂ y₃ b₁ b₂ 0 (by linarith) z₁ z₂ z₂]
    ring
  have heq0 : b₁ * sixVol y₁ y₂ y₃ z₁ + b₂ * sixVol y₁ y₂ y₃ z₂ = 0 :=
    hv_seg.symm.trans hv_tri
  rcases mul_pos_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm1 : 0 ≤ b₁ * sixVol y₁ y₂ y₃ z₁ := mul_nonneg hb₁ h1.le
    have hm2 : 0 ≤ b₂ * sixVol y₁ y₂ y₃ z₂ := mul_nonneg hb₂ h2.le
    have h01 : b₁ * sixVol y₁ y₂ y₃ z₁ = 0 := by linarith
    have h02 : b₂ * sixVol y₁ y₂ y₃ z₂ = 0 := by linarith
    have hb10 : b₁ = 0 := (mul_eq_zero.mp h01).resolve_right h1.ne'
    have hb20 : b₂ = 0 := (mul_eq_zero.mp h02).resolve_right h2.ne'
    linarith
  · have hm1 : b₁ * sixVol y₁ y₂ y₃ z₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₁ h1.le
    have hm2 : b₂ * sixVol y₁ y₂ y₃ z₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₂ h2.le
    have h01 : b₁ * sixVol y₁ y₂ y₃ z₁ = 0 := by linarith
    have h02 : b₂ * sixVol y₁ y₂ y₃ z₂ = 0 := by linarith
    have hb10 : b₁ = 0 := (mul_eq_zero.mp h01).resolve_right h1.ne
    have hb20 : b₂ = 0 := (mul_eq_zero.mp h02).resolve_right h2.ne
    linarith

/-- Opposite-sign disjointness: if any two of the cyclic determinants `e₁ = sixVol z₁ z₂ y₁ y₂`,
`e₂ = sixVol z₁ z₂ y₂ y₃`, `e₃ = sixVol z₁ z₂ y₃ y₁` have strictly opposite signs, then the closed
triangle `{y₁, y₂, y₃}` and the closed segment `{z₁, z₂}` are disjoint. -/
theorem disjoint_convexHull_of_sixVol_opp_sign {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (he : sixVol z₁ z₂ y₁ y₂ * sixVol z₁ z₂ y₂ y₃ < 0 ∨
      sixVol z₁ z₂ y₂ y₃ * sixVol z₁ z₂ y₃ y₁ < 0 ∨
      sixVol z₁ z₂ y₃ y₁ * sixVol z₁ z₂ y₁ y₂ < 0) :
    convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_tri, hx_seg⟩
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hxa⟩ := mem_convexHull_triple_iff.mp hx_tri
  obtain ⟨b₁, b₂, -, -, hbsum, hxb⟩ := mem_convexHull_pair_iff.mp hx_seg
  have hv_seg : sixVol z₁ z₂ x y₁ = 0 ∧ sixVol z₁ z₂ x y₂ = 0 ∧ sixVol z₁ z₂ x y₃ = 0 := by
    have hlin : ∀ u : EuclideanSpace ℝ (Fin 3), sixVol z₁ z₂ x u = 0 := by
      intro u
      have hx' : x = b₁ • z₁ + b₂ • z₂ + (0 : ℝ) • z₂ := by rw [← hxb]; simp
      have heq : sixVol z₁ z₂ x u = -sixVol z₁ z₂ u x := sixVol_swap23 z₁ z₂ u x
      rw [heq, hx', sixVol_linear_fourth z₁ z₂ u b₁ b₂ 0 (by linarith) z₁ z₂ z₂,
        sixVol_self_first, sixVol_self_second]
      ring
    exact ⟨hlin y₁, hlin y₂, hlin y₃⟩
  set e₁ := sixVol z₁ z₂ y₁ y₂
  set e₂ := sixVol z₁ z₂ y₂ y₃
  set e₃ := sixVol z₁ z₂ y₃ y₁
  have hrel1 : a₂ * e₁ - a₃ * e₃ = 0 := by
    have h1 : sixVol z₁ z₂ y₁ x = a₂ * e₁ - a₃ * e₃ := by
      rw [← hxa, sixVol_linear_fourth z₁ z₂ y₁ a₁ a₂ a₃ hasum y₁ y₂ y₃,
        sixVol_self_third, show sixVol z₁ z₂ y₁ y₃ = -e₃ from sixVol_swap23 z₁ z₂ y₃ y₁]
      ring
    have hswap : sixVol z₁ z₂ y₁ x = -sixVol z₁ z₂ x y₁ := sixVol_swap23 z₁ z₂ x y₁
    rw [← h1, hswap, hv_seg.1, neg_zero]
  have hrel2 : a₃ * e₂ - a₁ * e₁ = 0 := by
    have h2 : sixVol z₁ z₂ y₂ x = a₃ * e₂ - a₁ * e₁ := by
      rw [← hxa, sixVol_linear_fourth z₁ z₂ y₂ a₁ a₂ a₃ hasum y₁ y₂ y₃,
        sixVol_self_third, show sixVol z₁ z₂ y₂ y₁ = -e₁ from sixVol_swap23 z₁ z₂ y₁ y₂]
      ring
    have hswap : sixVol z₁ z₂ y₂ x = -sixVol z₁ z₂ x y₂ := sixVol_swap23 z₁ z₂ x y₂
    rw [← h2, hswap, hv_seg.2.1, neg_zero]
  have hrel3 : a₁ * e₃ - a₂ * e₂ = 0 := by
    have h3 : sixVol z₁ z₂ y₃ x = a₁ * e₃ - a₂ * e₂ := by
      rw [← hxa, sixVol_linear_fourth z₁ z₂ y₃ a₁ a₂ a₃ hasum y₁ y₂ y₃,
        sixVol_self_third, show sixVol z₁ z₂ y₃ y₂ = -e₂ from sixVol_swap23 z₁ z₂ y₂ y₃]
      ring
    have hswap : sixVol z₁ z₂ y₃ x = -sixVol z₁ z₂ x y₃ := sixVol_swap23 z₁ z₂ x y₃
    rw [← h3, hswap, hv_seg.2.2, neg_zero]
  have opp_absurd : ∀ {α β γ : ℝ} {u v w : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      u * v < 0 → β * u - γ * w = 0 → γ * v - α * u = 0 → False := by
    intro α β γ u v w hα hβ hγ hsum huv hbu hcv
    have hune : u ≠ 0 := fun hu ↦ by simp [hu] at huv
    have hvne : v ≠ 0 := fun hv ↦ by simp [hv] at huv
    have hcv_eq : γ * v = α * u := by linarith
    have hγ0 : γ = 0 := by
      by_contra hγne
      have hmul : (γ * v) * (α * u) = (γ * α) * (u * v) := by ring
      rw [hcv_eq] at hmul
      have hsq : 0 ≤ (α * u) * (α * u) := mul_self_nonneg (α * u)
      rcases eq_or_lt_of_le hα with rfl | hαpos
      · simp only [zero_mul, mul_eq_zero] at hcv_eq
        exact hγne (hcv_eq.resolve_right hvne)
      · have hga_pos : 0 < γ * α := mul_pos (lt_of_le_of_ne hγ (Ne.symm hγne)) hαpos
        nlinarith
    have hau0 : α * u = 0 := by rw [← hcv_eq, hγ0, zero_mul]
    have hα0 : α = 0 := (mul_eq_zero.mp hau0).resolve_right hune
    have hβ1 : β = 1 := by linarith
    rw [hβ1, hγ0, one_mul, zero_mul, sub_zero] at hbu
    exact hune hbu
  rcases he with h12 | h23 | h31
  · exact opp_absurd (w := e₃) ha₁ ha₂ ha₃ hasum h12 (by linarith) (by linarith)
  · exact opp_absurd (w := e₁) ha₂ ha₃ ha₁ (by linarith) h23 (by linarith) (by linarith)
  · exact opp_absurd (w := e₂) ha₃ ha₁ ha₂ (by linarith) h31 (by linarith) (by linarith)

/-- Positive intersection criterion: if `d₁ = sixVol y₁ y₂ y₃ z₁` and `d₂ = sixVol y₁ y₂ y₃ z₂`
have strictly opposite signs, and `e₁ = sixVol z₁ z₂ y₁ y₂`, `e₂ = sixVol z₁ z₂ y₂ y₃`,
`e₃ = sixVol z₁ z₂ y₃ y₁` are all strictly positive or all strictly negative, then the closed
triangle `{y₁, y₂, y₃}` and the closed segment `{z₁, z₂}` intersect. -/
theorem nonempty_inter_convexHull_of_sixVol_same_sign {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (hd : sixVol y₁ y₂ y₃ z₁ * sixVol y₁ y₂ y₃ z₂ < 0)
    (he : (0 < sixVol z₁ z₂ y₁ y₂ ∧ 0 < sixVol z₁ z₂ y₂ y₃ ∧ 0 < sixVol z₁ z₂ y₃ y₁) ∨
      (sixVol z₁ z₂ y₁ y₂ < 0 ∧ sixVol z₁ z₂ y₂ y₃ < 0 ∧ sixVol z₁ z₂ y₃ y₁ < 0)) :
    (convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  set d₁ := sixVol y₁ y₂ y₃ z₁
  set d₂ := sixVol y₁ y₂ y₃ z₂
  set e₁ := sixVol z₁ z₂ y₁ y₂
  set e₂ := sixVol z₁ z₂ y₂ y₃
  set e₃ := sixVol z₁ z₂ y₃ y₁
  have hsum_rel : e₁ + e₂ + e₃ = d₂ - d₁ := by
    simp only [e₁, e₂, e₃, d₁, d₂, sixVol_def]; ring
  have hcramer : e₂ • y₁ + e₃ • y₂ + e₁ • y₃ = d₂ • z₁ - d₁ • z₂ := by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      dsimp only [e₁, e₂, e₃, d₁, d₂, sixVol_def]
      ring
  have hden : d₂ - d₁ ≠ 0 := by
    rcases mul_neg_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hes_ne : e₁ + e₂ + e₃ ≠ 0 := hsum_rel ▸ hden
  let x : EuclideanSpace ℝ (Fin 3) := (d₂ - d₁)⁻¹ • (e₂ • y₁ + e₃ • y₂ + e₁ • y₃)
  have hx_seg : x = ((d₂ - d₁)⁻¹ * d₂) • z₁ + ((d₂ - d₁)⁻¹ * (-d₁)) • z₂ := by
    simp only [x, hcramer]
    module
  have ha_nonneg : 0 ≤ (e₁ + e₂ + e₃)⁻¹ * e₁ ∧ 0 ≤ (e₁ + e₂ + e₃)⁻¹ * e₂ ∧
      0 ≤ (e₁ + e₂ + e₃)⁻¹ * e₃ := by
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hs : 0 < e₁ + e₂ + e₃ := by linarith
      exact ⟨mul_nonneg (inv_nonneg.mpr hs.le) h1.le,
        mul_nonneg (inv_nonneg.mpr hs.le) h2.le,
        mul_nonneg (inv_nonneg.mpr hs.le) h3.le⟩
    · have hs : e₁ + e₂ + e₃ < 0 := by linarith
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.le) h1.le,
        mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.le) h2.le,
        mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.le) h3.le⟩
  have hb_nonneg : 0 ≤ (d₂ - d₁)⁻¹ * d₂ ∧ 0 ≤ (d₂ - d₁)⁻¹ * (-d₁) := by
    rcases mul_neg_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs : d₂ - d₁ < 0 := by linarith
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.le) h2.le,
        mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.le) (by linarith)⟩
    · have hs : 0 < d₂ - d₁ := by linarith
      exact ⟨mul_nonneg (inv_nonneg.mpr hs.le) h2.le,
        mul_nonneg (inv_nonneg.mpr hs.le) (by linarith)⟩
  refine ⟨x, ?_, ?_⟩
  · refine mem_convexHull_triple_iff.mpr
      ⟨(e₁ + e₂ + e₃)⁻¹ * e₂, (e₁ + e₂ + e₃)⁻¹ * e₃, (e₁ + e₂ + e₃)⁻¹ * e₁,
        ha_nonneg.2.1, ha_nonneg.2.2, ha_nonneg.1, ?_, ?_⟩
    · calc (e₁ + e₂ + e₃)⁻¹ * e₂ + (e₁ + e₂ + e₃)⁻¹ * e₃ + (e₁ + e₂ + e₃)⁻¹ * e₁
          = (e₁ + e₂ + e₃)⁻¹ * (e₁ + e₂ + e₃) := by ring
        _ = 1 := inv_mul_cancel₀ hes_ne
    · rw [hsum_rel]; simp only [x]; module
  · refine mem_convexHull_pair_iff.mpr
      ⟨(d₂ - d₁)⁻¹ * d₂, (d₂ - d₁)⁻¹ * (-d₁), hb_nonneg.1, hb_nonneg.2, ?_, hx_seg.symm⟩
    calc (d₂ - d₁)⁻¹ * d₂ + (d₂ - d₁)⁻¹ * (-d₁)
        = (d₂ - d₁)⁻¹ * (d₂ - d₁) := by ring
      _ = 1 := inv_mul_cancel₀ hden

/-- Single shared vertex intersection criterion: if `sixVol y₁ y₂ y₃ z₂ ≠ 0`, then the closed
triangle `{y₁, y₂, y₃}` and the closed segment `{y₁, z₂}` meet only at `{y₁}`. -/
theorem inter_convexHull_subset_singleton_of_sixVol_ne_zero
    {y₁ y₂ y₃ z₂ : EuclideanSpace ℝ (Fin 3)} (h : sixVol y₁ y₂ y₃ z₂ ≠ 0) :
    convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ({y₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ({y₁} : Set _) := by
  rintro x ⟨hx_tri, hx_seg⟩
  obtain ⟨a₁, a₂, a₃, -, -, -, hasum, hxa⟩ := mem_convexHull_triple_iff.mp hx_tri
  obtain ⟨b₁, b₂, hb₁, hb₂, hbsum, hxb⟩ := mem_convexHull_pair_iff.mp hx_seg
  have hv_tri : sixVol y₁ y₂ y₃ x = 0 := by
    rw [← hxa, sixVol_linear_fourth y₁ y₂ y₃ a₁ a₂ a₃ hasum y₁ y₂ y₃,
      sixVol_self_first, sixVol_self_second, sixVol_self_third]
    ring
  have hv_seg : sixVol y₁ y₂ y₃ x = b₂ * sixVol y₁ y₂ y₃ z₂ := by
    have heq : x = b₁ • y₁ + b₂ • z₂ + (0 : ℝ) • z₂ := by rw [← hxb]; simp
    rw [heq, sixVol_linear_fourth y₁ y₂ y₃ b₁ b₂ 0 (by linarith) y₁ z₂ z₂, sixVol_self_first]
    ring
  have hb20 : b₂ = 0 := (mul_eq_zero.mp (hv_seg.symm.trans hv_tri)).resolve_right h
  have hb11 : b₁ = 1 := by linarith
  simp only [Set.mem_singleton_iff]
  rw [← hxb, hb11, hb20, one_smul, zero_smul, add_zero]

private lemma convexHull_pair_sub_vertex {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ t₁ ∩ t₂) (ht₁ : t₁.card = 3) (ht₂ : t₂.card = 3)
    (hedge : ∀ s : Finset V, s ⊆ t₁ → s.card = 2 →
      convexHull ℝ (p '' (t₂ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₂ ∩ s : Finset V) : Set V)))
    (hedge2 : ∀ s : Finset V, s ⊆ t₂ → s.card = 2 →
      convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₁ ∩ s : Finset V) : Set V))) :
    convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (t₂ : Set V)) ⊆
      convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) := by
  have hv₁ : v₀ ∈ t₁ := (Finset.mem_inter.mp hv₀).1
  have hv₂ : v₀ ∈ t₂ := (Finset.mem_inter.mp hv₀).2
  let t₁' := t₁.erase v₀
  let t₂' := t₂.erase v₀
  have ht₁' : t₁'.card = 2 := by rw [Finset.card_erase_of_mem hv₁, ht₁]
  have ht₂' : t₂'.card = 2 := by rw [Finset.card_erase_of_mem hv₂, ht₂]
  obtain ⟨u₁, u₂, hu12, ht₁'_eq⟩ := Finset.card_eq_two.mp ht₁'
  obtain ⟨w₁, w₂, hw12, ht₂'_eq⟩ := Finset.card_eq_two.mp ht₂'
  have ht₁_eq : t₁ = {v₀, u₁, u₂} := by rw [← ht₁'_eq, Finset.insert_erase hv₁]
  have ht₂_eq : t₂ = {v₀, w₁, w₂} := by rw [← ht₂'_eq, Finset.insert_erase hv₂]
  have hu12_sub : ({u₁, u₂} : Finset V) ⊆ t₁ := by
    rw [ht₁_eq]; intro z hz; simp at hz ⊢; tauto
  have hw12_sub : ({w₁, w₂} : Finset V) ⊆ t₂ := by
    rw [ht₂_eq]; intro z hz; simp at hz ⊢; tauto
  have hch_t₁ : p '' (t₁ : Set V) = {p v₀, p u₁, p u₂} := by
    rw [ht₁_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have hch_t₂ : p '' (t₂ : Set V) = {p v₀, p w₁, p w₂} := by
    rw [ht₂_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  rintro x ⟨hx₁, hx₂⟩
  rw [hch_t₁] at hx₁
  rw [hch_t₂] at hx₂
  obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, hxa⟩ := mem_convexHull_triple_iff.mp hx₁
  obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, hxb⟩ := mem_convexHull_triple_iff.mp hx₂
  have hv₀_mem : p v₀ ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) :=
    subset_convexHull ℝ _ ⟨v₀, hv₀, rfl⟩
  by_cases ha01 : a₀ = 1
  · have ha12 : a₁ = 0 ∧ a₂ = 0 := ⟨by linarith, by linarith⟩
    have hx_eq : x = p v₀ := by rw [← hxa, ha01, ha12.1, ha12.2]; simp
    exact hx_eq ▸ hv₀_mem
  by_cases hb01 : b₀ = 1
  · have hb12 : b₁ = 0 ∧ b₂ = 0 := ⟨by linarith, by linarith⟩
    have hx_eq : x = p v₀ := by rw [← hxb, hb01, hb12.1, hb12.2]; simp
    exact hx_eq ▸ hv₀_mem
  have ha_lt : a₀ < 1 := lt_of_le_of_ne (by linarith) ha01
  have hb_lt : b₀ < 1 := lt_of_le_of_ne (by linarith) hb01
  have hcombine : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      0 ≤ c → c < 1 → y ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) →
      x = c • p v₀ + (1 - c) • y → x ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) := by
    intro c y hc0 hc1 hy hxy
    rw [hxy]
    exact (convex_convexHull ℝ _) hv₀_mem hy hc0 (sub_nonneg.mpr hc1.le) (add_sub_cancel c 1)
  rcases le_total a₀ b₀ with hab | hba
  · let y := (1 - a₀)⁻¹ • (x - a₀ • p v₀)
    have hden : 1 - a₀ ≠ 0 := sub_ne_zero.mpr ha_lt.ne'
    have hden_pos : 0 < 1 - a₀ := sub_pos.mpr ha_lt
    have hy_u : y ∈ convexHull ℝ (p '' (({u₁, u₂} : Finset V) : Set V)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      refine mem_convexHull_pair_iff.mpr ⟨(1 - a₀)⁻¹ * a₁, (1 - a₀)⁻¹ * a₂,
        mul_nonneg (inv_nonneg.mpr hden_pos.le) ha₁, mul_nonneg (inv_nonneg.mpr hden_pos.le) ha₂,
        ?_, ?_⟩
      · calc (1 - a₀)⁻¹ * a₁ + (1 - a₀)⁻¹ * a₂ = (1 - a₀)⁻¹ * (a₁ + a₂) := by ring
          _ = (1 - a₀)⁻¹ * (1 - a₀) := by rw [show a₁ + a₂ = 1 - a₀ by linarith]
          _ = 1 := inv_mul_cancel₀ hden
      · simp only [y, ← hxa]; module
    have hy_t2 : y ∈ convexHull ℝ (p '' (t₂ : Set V)) := by
      rw [hch_t₂]
      refine mem_convexHull_triple_iff.mpr ⟨(1 - a₀)⁻¹ * (b₀ - a₀), (1 - a₀)⁻¹ * b₁,
        (1 - a₀)⁻¹ * b₂, mul_nonneg (inv_nonneg.mpr hden_pos.le) (sub_nonneg.mpr hab),
        mul_nonneg (inv_nonneg.mpr hden_pos.le) hb₁, mul_nonneg (inv_nonneg.mpr hden_pos.le) hb₂,
        ?_, ?_⟩
      · calc (1 - a₀)⁻¹ * (b₀ - a₀) + (1 - a₀)⁻¹ * b₁ + (1 - a₀)⁻¹ * b₂
            = (1 - a₀)⁻¹ * (b₀ + b₁ + b₂ - a₀) := by ring
          _ = (1 - a₀)⁻¹ * (1 - a₀) := by rw [hbsum]
          _ = 1 := inv_mul_cancel₀ hden
      · simp only [y, ← hxb]; module
    have hy_inter := hedge {u₁, u₂} hu12_sub (Finset.card_pair hu12) ⟨hy_t2, hy_u⟩
    have hsub_inter : t₂ ∩ ({u₁, u₂} : Finset V) ⊆ t₁ ∩ t₂ :=
      Finset.subset_inter (Finset.inter_subset_right.trans hu12_sub) Finset.inter_subset_left
    have hy_t12 : y ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) :=
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub_inter)) hy_inter
    refine hcombine a₀ y ha₀ ha_lt hy_t12 ?_
    simp only [y]; rw [smul_inv_smul₀ hden]; abel
  · let y := (1 - b₀)⁻¹ • (x - b₀ • p v₀)
    have hden : 1 - b₀ ≠ 0 := sub_ne_zero.mpr hb_lt.ne'
    have hden_pos : 0 < 1 - b₀ := sub_pos.mpr hb_lt
    have hy_w : y ∈ convexHull ℝ (p '' (({w₁, w₂} : Finset V) : Set V)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      refine mem_convexHull_pair_iff.mpr ⟨(1 - b₀)⁻¹ * b₁, (1 - b₀)⁻¹ * b₂,
        mul_nonneg (inv_nonneg.mpr hden_pos.le) hb₁, mul_nonneg (inv_nonneg.mpr hden_pos.le) hb₂,
        ?_, ?_⟩
      · calc (1 - b₀)⁻¹ * b₁ + (1 - b₀)⁻¹ * b₂ = (1 - b₀)⁻¹ * (b₁ + b₂) := by ring
          _ = (1 - b₀)⁻¹ * (1 - b₀) := by rw [show b₁ + b₂ = 1 - b₀ by linarith]
          _ = 1 := inv_mul_cancel₀ hden
      · simp only [y, ← hxb]; module
    have hy_t1 : y ∈ convexHull ℝ (p '' (t₁ : Set V)) := by
      rw [hch_t₁]
      refine mem_convexHull_triple_iff.mpr ⟨(1 - b₀)⁻¹ * (a₀ - b₀), (1 - b₀)⁻¹ * a₁,
        (1 - b₀)⁻¹ * a₂, mul_nonneg (inv_nonneg.mpr hden_pos.le) (sub_nonneg.mpr hba),
        mul_nonneg (inv_nonneg.mpr hden_pos.le) ha₁, mul_nonneg (inv_nonneg.mpr hden_pos.le) ha₂,
        ?_, ?_⟩
      · calc (1 - b₀)⁻¹ * (a₀ - b₀) + (1 - b₀)⁻¹ * a₁ + (1 - b₀)⁻¹ * a₂
            = (1 - b₀)⁻¹ * (a₀ + a₁ + a₂ - b₀) := by ring
          _ = (1 - b₀)⁻¹ * (1 - b₀) := by rw [hasum]
          _ = 1 := inv_mul_cancel₀ hden
      · simp only [y, ← hxa]; module
    have hy_inter := hedge2 {w₁, w₂} hw12_sub (Finset.card_pair hw12) ⟨hy_t1, hy_w⟩
    have hsub_inter : t₁ ∩ ({w₁, w₂} : Finset V) ⊆ t₁ ∩ t₂ :=
      Finset.subset_inter Finset.inter_subset_left (Finset.inter_subset_right.trans hw12_sub)
    have hy_t12 : y ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) :=
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub_inter)) hy_inter
    refine hcombine b₀ y hb₀ hb_lt hy_t12 ?_
    simp only [y]; rw [smul_inv_smul₀ hden]; abel

private lemma empty_inter_of_disjoint_triangles_aux {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : Finset V}
    (hdisj : Disjoint t₁ t₂) (ht₁ : t₁.card = 3) (ht₂ : t₂.card = 3)
    (hedge₁ : ∀ s : Finset V, s ⊆ t₁ → s.card = 2 →
      convexHull ℝ (p '' (t₂ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₂ ∩ s : Finset V) : Set V)))
    (hedge₂ : ∀ s : Finset V, s ⊆ t₂ → s.card = 2 →
      convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₁ ∩ s : Finset V) : Set V))) :
    convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (t₂ : Set V)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, ht₁_eq⟩ := Finset.card_eq_three.mp ht₁
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, ht₂_eq⟩ := Finset.card_eq_three.mp ht₂
  have hch_t₁ : p '' (t₁ : Set V) = {p u₁, p u₂, p u₃} := by
    rw [ht₁_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have hch_t₂ : p '' (t₂ : Set V) = {p w₁, p w₂, p w₃} := by
    rw [ht₂_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  rw [hch_t₁] at hx₁
  rw [hch_t₂] at hx₂
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hxa⟩ := mem_convexHull_triple_iff.mp hx₁
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, hxb⟩ := mem_convexHull_triple_iff.mp hx₂
  let vecs : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![p u₂ - p u₁, p u₃ - p u₁, -(p w₂ - p w₁), -(p w₃ - p w₁)]
  have hnotli : ¬ LinearIndependent ℝ vecs := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨g, hgsum, k₀, hgk0⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  let α : Fin 3 → ℝ := ![-(g 0 + g 1), g 0, g 1]
  let β : Fin 3 → ℝ := ![-(g 2 + g 3), g 2, g 3]
  have hα_sum : α 0 + α 1 + α 2 = 0 := by simp [α]
  have hβ_sum : β 0 + β 1 + β 2 = 0 := by simp [β]
  have hαβ_eq : α 0 • p u₁ + α 1 • p u₂ + α 2 • p u₃ =
      β 0 • p w₁ + β 1 • p w₂ + β 2 • p w₃ := by
    rw [Fin.sum_univ_four] at hgsum
    simp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hgsum
    have hdiff : α 0 • p u₁ + α 1 • p u₂ + α 2 • p u₃ -
        (β 0 • p w₁ + β 1 • p w₂ + β 2 • p w₃) = 0 := by
      calc α 0 • p u₁ + α 1 • p u₂ + α 2 • p u₃ - (β 0 • p w₁ + β 1 • p w₂ + β 2 • p w₃)
          = g 0 • (p u₂ - p u₁) + g 1 • (p u₃ - p u₁) +
              g 2 • (-(p w₂ - p w₁)) + g 3 • (-(p w₃ - p w₁)) := by
            simp only [α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            module
        _ = 0 := hgsum
    exact sub_eq_zero.mp hdiff
  let d : Fin 6 → ℝ := ![α 0, α 1, α 2, β 0, β 1, β 2]
  let c : Fin 6 → ℝ := ![a₁, a₂, a₃, b₁, b₂, b₃]
  have hd_ne : ∃ i : Fin 6, d i ≠ 0 := by
    fin_cases k₀
    · exact ⟨1, by simpa [d, α] using hgk0⟩
    · exact ⟨2, by simpa [d, α] using hgk0⟩
    · exact ⟨4, by simpa [d, β] using hgk0⟩
    · exact ⟨5, by simpa [d, β] using hgk0⟩
  have hd_neg : ∃ i : Fin 6, d i < 0 := by
    by_contra hnone
    push Not at hnone
    have hα0 := hnone 0; have hα1 := hnone 1; have hα2 := hnone 2
    have hβ0 := hnone 3; have hβ1 := hnone 4; have hβ2 := hnone 5
    have hα_z : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
      have h0 : 0 ≤ α 0 := hα0; have h1 : 0 ≤ α 1 := hα1; have h2 : 0 ≤ α 2 := hα2
      exact ⟨by linarith [hα_sum], by linarith [hα_sum], by linarith [hα_sum]⟩
    have hβ_z : β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0 := by
      have h0 : 0 ≤ β 0 := hβ0; have h1 : 0 ≤ β 1 := hβ1; have h2 : 0 ≤ β 2 := hβ2
      exact ⟨by linarith [hβ_sum], by linarith [hβ_sum], by linarith [hβ_sum]⟩
    obtain ⟨i, hi⟩ := hd_ne
    fin_cases i <;> simp only [d] at hi
    · exact hi hα_z.1
    · exact hi hα_z.2.1
    · exact hi hα_z.2.2
    · exact hi hβ_z.1
    · exact hi hβ_z.2.1
    · exact hi hβ_z.2.2
  let ratios : Fin 6 → ℝ := fun i ↦ if d i < 0 then -c i / d i else 0
  let S := Finset.univ.filter fun i : Fin 6 ↦ d i < 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hd_neg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let t := S.inf' hS_ne ratios
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne ratios
  have ht_nonneg : 0 ≤ t := by
    dsimp only [t]
    rw [hi₀_eq]
    have hdi0 : d i₀ < 0 := (Finset.mem_filter.mp hi₀).2
    have hci0 : 0 ≤ c i₀ := by
      fin_cases i₀ <;> simp only [c] <;> assumption
    dsimp only [ratios]
    rw [ite_eq_left hdi0]
    exact div_nonneg_of_nonpos (by linarith) hdi0.le
  have hc_ge : ∀ i : Fin 6, 0 ≤ c i + t * d i := by
    intro i
    have hci : 0 ≤ c i := by
      fin_cases i <;> simp only [c] <;> assumption
    by_cases hdi : d i < 0
    · have hle : t ≤ ratios i :=
        Finset.inf'_le ratios (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
      dsimp only [ratios] at hle
      rw [ite_eq_left hdi] at hle
      have hmul : -c i ≤ t * d i := by
        have h1 : t * (-d i) ≤ (-c i / d i) * (-d i) := mul_le_mul_of_nonneg_right hle (by linarith)
        have hdne : d i ≠ 0 := hdi.ne
        have h2 : (-c i / d i) * (-d i) = c i := by field_simp [hdne]
        linarith
      linarith
    · exact add_nonneg hci (mul_nonneg ht_nonneg (not_lt.mp hdi))
  have hc_zero : c i₀ + t * d i₀ = 0 := by
    have hdi0 : d i₀ < 0 := (Finset.mem_filter.mp hi₀).2
    have hteq : t = -c i₀ / d i₀ := by
      dsimp only [t]; rw [hi₀_eq]; dsimp only [ratios]; rw [ite_eq_left hdi0]
    rw [hteq]
    have hdne : d i₀ ≠ 0 := hdi0.ne
    field_simp [hdne]
    ring
  let x' := (a₁ + t * α 0) • p u₁ + (a₂ + t * α 1) • p u₂ + (a₃ + t * α 2) • p u₃
  have hx'_eq : x' = (b₁ + t * β 0) • p w₁ + (b₂ + t * β 1) • p w₂ + (b₃ + t * β 2) • p w₃ := by
    calc x' = (a₁ • p u₁ + a₂ • p u₂ + a₃ • p u₃) +
          t • (α 0 • p u₁ + α 1 • p u₂ + α 2 • p u₃) := by module
      _ = (b₁ • p w₁ + b₂ • p w₂ + b₃ • p w₃) +
          t • (β 0 • p w₁ + β 1 • p w₂ + β 2 • p w₃) := by rw [hxa, ← hxb, hαβ_eq]
      _ = (b₁ + t * β 0) • p w₁ + (b₂ + t * β 1) • p w₂ + (b₃ + t * β 2) • p w₃ := by module
  have ha'_nonneg : 0 ≤ a₁ + t * α 0 ∧ 0 ≤ a₂ + t * α 1 ∧ 0 ≤ a₃ + t * α 2 :=
    ⟨hc_ge 0, hc_ge 1, hc_ge 2⟩
  have hb'_nonneg : 0 ≤ b₁ + t * β 0 ∧ 0 ≤ b₂ + t * β 1 ∧ 0 ≤ b₃ + t * β 2 :=
    ⟨hc_ge 3, hc_ge 4, hc_ge 5⟩
  have ha'_sum : (a₁ + t * α 0) + (a₂ + t * α 1) + (a₃ + t * α 2) = 1 := by
    linear_combination hasum + t * hα_sum
  have hb'_sum : (b₁ + t * β 0) + (b₂ + t * β 1) + (b₃ + t * β 2) = 1 := by
    linear_combination hbsum + t * hβ_sum
  have hx'_t1 : x' ∈ convexHull ℝ (p '' (t₁ : Set V)) := by
    rw [hch_t₁]
    exact mem_convexHull_triple_iff.mpr ⟨_, _, _, ha'_nonneg.1, ha'_nonneg.2.1, ha'_nonneg.2.2,
      ha'_sum, rfl⟩
  have hx'_t2 : x' ∈ convexHull ℝ (p '' (t₂ : Set V)) := by
    rw [hch_t₂]
    exact mem_convexHull_triple_iff.mpr ⟨_, _, _, hb'_nonneg.1, hb'_nonneg.2.1, hb'_nonneg.2.2,
      hb'_sum, hx'_eq.symm⟩
  have hdisj_hull : ∀ {s : Finset V}, s ⊆ t₁ → s.card = 2 →
      x' ∈ convexHull ℝ (p '' (s : Set V)) → False := by
    intro s hs_sub hs_card hx's
    have hmem := hedge₁ s hs_sub hs_card ⟨hx'_t2, hx's⟩
    have hinter_empty : t₂ ∩ s = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_right hs_sub)
    rw [hinter_empty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hmem
    exact hmem
  have hdisj_hull2 : ∀ {s : Finset V}, s ⊆ t₂ → s.card = 2 →
      x' ∈ convexHull ℝ (p '' (s : Set V)) → False := by
    intro s hs_sub hs_card hx's
    have hmem := hedge₂ s hs_sub hs_card ⟨hx'_t1, hx's⟩
    have hinter_empty : t₁ ∩ s = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hs_sub)
    rw [hinter_empty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hmem
    exact hmem
  fin_cases i₀
  · have hz : a₁ + t * α 0 = 0 := hc_zero
    refine hdisj_hull (s := {u₂, u₃}) (by rw [ht₁_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hu23) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨a₂ + t * α 1, a₃ + t * α 2, ha'_nonneg.2.1,
      ha'_nonneg.2.2, by linarith [ha'_sum], by simp [x', hz]⟩
  · have hz : a₂ + t * α 1 = 0 := hc_zero
    refine hdisj_hull (s := {u₁, u₃}) (by rw [ht₁_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hu13) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨a₁ + t * α 0, a₃ + t * α 2, ha'_nonneg.1,
      ha'_nonneg.2.2, by linarith [ha'_sum], by simp [x', hz]⟩
  · have hz : a₃ + t * α 2 = 0 := hc_zero
    refine hdisj_hull (s := {u₁, u₂}) (by rw [ht₁_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hu12) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨a₁ + t * α 0, a₂ + t * α 1, ha'_nonneg.1,
      ha'_nonneg.2.1, by linarith [ha'_sum], by simp [x', hz]⟩
  · have hz : b₁ + t * β 0 = 0 := hc_zero
    refine hdisj_hull2 (s := {w₂, w₃}) (by rw [ht₂_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hw23) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨b₂ + t * β 1, b₃ + t * β 2, hb'_nonneg.2.1,
      hb'_nonneg.2.2, by linarith [hb'_sum], by rw [hx'_eq, hz]; simp⟩
  · have hz : b₂ + t * β 1 = 0 := hc_zero
    refine hdisj_hull2 (s := {w₁, w₃}) (by rw [ht₂_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hw13) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨b₁ + t * β 0, b₃ + t * β 2, hb'_nonneg.1,
      hb'_nonneg.2.2, by linarith [hb'_sum], by rw [hx'_eq, hz]; simp⟩
  · have hz : b₃ + t * β 2 = 0 := hc_zero
    refine hdisj_hull2 (s := {w₁, w₂}) (by rw [ht₂_eq]; intro z hz'; simp at hz' ⊢; tauto)
      (Finset.card_pair hw12) ?_
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    exact mem_convexHull_pair_iff.mpr ⟨b₁ + t * β 0, b₂ + t * β 1, hb'_nonneg.1,
      hb'_nonneg.2.1, by linarith [hb'_sum], by rw [hx'_eq, hz]; simp⟩

/-- Face-edge to face-face reduction: if two triangular faces `t₁, t₂` have the property that every
edge of either triangle intersects the other triangle only along their shared vertices, then
`convexHull (p(t₁)) ∩ convexHull (p(t₂)) ⊆ convexHull (p(t₁ ∩ t₂))`. -/
theorem convexHull_inter_subset_of_edge_checks {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : Finset V}
    (ht₁ : t₁.card = 3) (ht₂ : t₂.card = 3)
    (hedge₁ : ∀ s : Finset V, s ⊆ t₁ → s.card = 2 →
      convexHull ℝ (p '' (t₂ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₂ ∩ s : Finset V) : Set V)))
    (hedge₂ : ∀ s : Finset V, s ⊆ t₂ → s.card = 2 →
      convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
        convexHull ℝ (p '' ((t₁ ∩ s : Finset V) : Set V))) :
    convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (t₂ : Set V)) ⊆
      convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) := by
  by_cases hne : (t₁ ∩ t₂).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    exact convexHull_pair_sub_vertex hv₀ ht₁ ht₂ hedge₁ hedge₂
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint t₁ t₂ := Finset.disjoint_iff_inter_eq_empty.mpr hne
    rw [empty_inter_of_disjoint_triangles_aux hdisj ht₁ ht₂ hedge₁ hedge₂]
    exact Set.empty_subset _

end SegmentTriangle

/-! ### 4. Open Determinant-Sign Certification and Interval Arithmetic -/

section CertificationAndOpenStability

/-- Open determinant-sign certificate for non-self-intersection: for every triangle `t ∈ tris` and
every edge `e ∈ edges`:
- if `t` and `e` are disjoint, then either the endpoints of `e` lie on the same side of `t`
  (`0 < d₁ * d₂`), or two of the cyclic edge-vs-triangle-edge determinants have strictly opposite
  signs (`e₁ * e₂ < 0 ∨ e₂ * e₃ < 0 ∨ e₃ * e₁ < 0`);
- if `t ∩ e = {y₁}` with `e = {y₁, w}` and `w ∉ t`, then `sixVol` on `(t, w)` is nonzero. -/
def IsStep34Certified {V : Type*} [DecidableEq V]
    (tris edges : Finset (Finset V)) (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
    y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
    ∀ e ∈ edges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
      0 < sixVol (p y₁) (p y₂) (p y₃) (p z₁) * sixVol (p y₁) (p y₂) (p y₃) (p z₂) ∨
      sixVol (p z₁) (p z₂) (p y₁) (p y₂) * sixVol (p z₁) (p z₂) (p y₂) (p y₃) < 0 ∨
      sixVol (p z₁) (p z₂) (p y₂) (p y₃) * sixVol (p z₁) (p z₂) (p y₃) (p y₁) < 0 ∨
      sixVol (p z₁) (p z₂) (p y₃) (p y₁) * sixVol (p z₁) (p z₂) (p y₁) (p y₂) < 0) ∧
  (∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
    y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
    ∀ e ∈ edges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
      sixVol (p y₁) (p y₂) (p y₃) (p w) ≠ 0)

/-- Unfolding characterization of `IsStep34Certified`. -/
@[simp, grind =]
theorem isStep34Certified_iff {V : Type*} [DecidableEq V]
    (tris edges : Finset (Finset V)) (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsStep34Certified tris edges p ↔
      (∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
        y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ e ∈ edges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
          0 < sixVol (p y₁) (p y₂) (p y₃) (p z₁) * sixVol (p y₁) (p y₂) (p y₃) (p z₂) ∨
          sixVol (p z₁) (p z₂) (p y₁) (p y₂) * sixVol (p z₁) (p z₂) (p y₂) (p y₃) < 0 ∨
          sixVol (p z₁) (p z₂) (p y₂) (p y₃) * sixVol (p z₁) (p z₂) (p y₃) (p y₁) < 0 ∨
          sixVol (p z₁) (p z₂) (p y₃) (p y₁) * sixVol (p z₁) (p z₂) (p y₁) (p y₂) < 0) ∧
      (∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
        y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ e ∈ edges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
          sixVol (p y₁) (p y₂) (p y₃) (p w) ≠ 0) :=
  Iff.rfl

private lemma step34_edge_inter_subset {V : Type*} [DecidableEq V]
    {tris : Finset (Finset V)} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcert : IsStep34Certified tris (edgesOfTriangles tris) p)
    {t₁ t₂ s : Finset V} (ht₁ : t₁ ∈ tris) (ht₂ : t₂ ∈ tris) (ht₂c : t₂.card = 3)
    (hs_sub : s ⊆ t₁) (hs_card : s.card = 2) :
    convexHull ℝ (p '' (t₂ : Set V)) ∩ convexHull ℝ (p '' (s : Set V)) ⊆
      convexHull ℝ (p '' ((t₂ ∩ s : Finset V) : Set V)) := by
  have hs_edge : s ∈ edgesOfTriangles tris :=
    mem_edgesOfTriangles_iff.mpr ⟨hs_card, t₁, ht₁, hs_sub⟩
  have hle : (t₂ ∩ s).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hs_card.le
  interval_cases hcard : (t₂ ∩ s).card
  · have hdisj : Disjoint t₂ s :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard)
    obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, ht2_eq⟩ := Finset.card_eq_three.mp ht₂c
    obtain ⟨z₁, z₂, hz12, hs_eq⟩ := Finset.card_eq_two.mp hs_card
    have hst3 := hcert.1 t₂ ht₂ y₁ (by simp [ht2_eq]) y₂ (by simp [ht2_eq])
      y₃ (by simp [ht2_eq]) ht2_eq hy12 hy13 hy23 s hs_edge
      z₁ (by simp [hs_eq]) z₂ (by simp [hs_eq]) hs_eq hz12 hdisj
    have hch_t2 : p '' (t₂ : Set V) = {p y₁, p y₂, p y₃} := by
      rw [ht2_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hch_s : p '' (s : Set V) = {p z₁, p z₂} := by
      rw [hs_eq, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [hch_t2, hch_s]
    rcases hst3 with hd | he
    · rw [disjoint_convexHull_of_sixVol_mul_pos hd]
      exact Set.empty_subset _
    · rw [disjoint_convexHull_of_sixVol_opp_sign he]
      exact Set.empty_subset _
  · obtain ⟨y₁, hy1_inter⟩ := Finset.card_eq_one.mp hcard
    have hy1_t2 : y₁ ∈ t₂ := by
      have : y₁ ∈ t₂ ∩ s := by rw [hy1_inter]; exact Finset.mem_singleton_self y₁
      exact (Finset.mem_inter.mp this).1
    have hy1_s : y₁ ∈ s := by
      have : y₁ ∈ t₂ ∩ s := by rw [hy1_inter]; exact Finset.mem_singleton_self y₁
      exact (Finset.mem_inter.mp this).2
    have hse : (s.erase y₁).card = 1 := by rw [Finset.card_erase_of_mem hy1_s, hs_card]
    obtain ⟨w, hw_erase⟩ := Finset.card_eq_one.mp hse
    have hw_s : w ∈ s := by
      have : w ∈ s.erase y₁ := by rw [hw_erase]; exact Finset.mem_singleton_self w
      exact Finset.mem_of_mem_erase this
    have hwy1 : y₁ ≠ w := by
      intro heq; subst heq
      have : y₁ ∈ s.erase y₁ := by rw [hw_erase]; exact Finset.mem_singleton_self y₁
      exact Finset.notMem_erase y₁ s this
    have hs_eq : s = {y₁, w} := by
      rw [← Finset.insert_erase hy1_s, hw_erase]
    have hw_not_t2 : w ∉ t₂ := by
      intro hwt2
      have hwin : w ∈ t₂ ∩ s := Finset.mem_inter.mpr ⟨hwt2, hw_s⟩
      rw [hy1_inter, Finset.mem_singleton] at hwin
      exact hwy1 hwin.symm
    have ht2e : (t₂.erase y₁).card = 2 := by rw [Finset.card_erase_of_mem hy1_t2, ht₂c]
    obtain ⟨y₂, y₃, hy23, ht2e_eq⟩ := Finset.card_eq_two.mp ht2e
    have hy12 : y₁ ≠ y₂ := by
      intro heq; subst heq
      have : y₁ ∈ t₂.erase y₁ := by rw [ht2e_eq]; simp
      exact Finset.notMem_erase y₁ t₂ this
    have hy13 : y₁ ≠ y₃ := by
      intro heq; subst heq
      have : y₁ ∈ t₂.erase y₁ := by rw [ht2e_eq]; simp
      exact Finset.notMem_erase y₁ t₂ this
    have ht2_eq : t₂ = {y₁, y₂, y₃} := by rw [← ht2e_eq, Finset.insert_erase hy1_t2]
    have hnz := hcert.2 t₂ ht₂ y₁ (by simp [ht2_eq]) y₂ (by simp [ht2_eq]) y₃ (by simp [ht2_eq])
      ht2_eq hy12 hy13 hy23 s hs_edge w (by simp [hs_eq]) hs_eq hwy1 hw_not_t2
    have hch_t2 : p '' (t₂ : Set V) = {p y₁, p y₂, p y₃} := by
      rw [ht2_eq, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hch_s : p '' (s : Set V) = {p y₁, p w} := by
      rw [hs_eq, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [hch_t2, hch_s]
    refine (inter_convexHull_subset_singleton_of_sixVol_ne_zero hnz).trans ?_
    rw [Set.singleton_subset_iff]
    exact subset_convexHull ℝ _ ⟨y₁, by rw [hy1_inter]; simp, rfl⟩
  · have heq : t₂ ∩ s = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [heq]
    exact Set.inter_subset_right

/-- An open determinant-sign certificate together with facewise affine independence implies global
non-self-intersection (`HasNoSelfIntersections`). -/
theorem hasNoSelfIntersections_of_isStep34Certified {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {tris : Finset (Finset V)}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcov : ∀ σ ∈ K, ∃ t ∈ tris, σ ⊆ t)
    (htri : ∀ t ∈ tris, t.card = 3)
    (haff : ∀ t ∈ tris, AffineIndependent ℝ (fun v : t ↦ p v.1))
    (hcert : IsStep34Certified tris (edgesOfTriangles tris) p) :
    HasNoSelfIntersections K p := by
  refine hasNoSelfIntersections_of_convexHull_inter tris hcov haff fun t₁ ht₁ t₂ ht₂ ↦ ?_
  exact convexHull_inter_subset_of_edge_checks (htri t₁ ht₁) (htri t₂ ht₂)
    (fun s hs_sub hs_card ↦ step34_edge_inter_subset hcert ht₁ ht₂ (htri t₂ ht₂) hs_sub hs_card)
    (fun s hs_sub hs_card ↦ step34_edge_inter_subset hcert ht₂ ht₁ (htri t₁ ht₁) hs_sub hs_card)

/-- Evaluating `sixVol` on four vertices is continuous in the vertex placement map. -/
theorem continuous_sixVol_eval {V : Type*} (a b c d : V) :
    Continuous (fun p : V → EuclideanSpace ℝ (Fin 3) ↦ sixVol (p a) (p b) (p c) (p d)) := by
  have hc : ∀ v : V, ∀ i : Fin 3,
      Continuous (fun p : V → EuclideanSpace ℝ (Fin 3) ↦ p v i) := fun v i ↦
    (EuclideanSpace.proj i).continuous.comp (continuous_apply v)
  simp only [sixVol_def]
  fun_prop

/-- `IsStep34Certified` is an open condition on the space of vertex placements: if it holds at
`p`, it holds in a neighborhood of `p`. -/
theorem eventually_isStep34Certified {V : Type*} [DecidableEq V]
    {tris edges : Finset (Finset V)} {p : V → EuclideanSpace ℝ (Fin 3)}
    (h : IsStep34Certified tris edges p) :
    ∀ᶠ q in nhds p, IsStep34Certified tris edges q := by
  have h1 : ∀ᶠ q in nhds p,
      ∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
        y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ e ∈ edges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
          0 < sixVol (q y₁) (q y₂) (q y₃) (q z₁) * sixVol (q y₁) (q y₂) (q y₃) (q z₂) ∨
          sixVol (q z₁) (q z₂) (q y₁) (q y₂) * sixVol (q z₁) (q z₂) (q y₂) (q y₃) < 0 ∨
          sixVol (q z₁) (q z₂) (q y₂) (q y₃) * sixVol (q z₁) (q z₂) (q y₃) (q y₁) < 0 ∨
          sixVol (q z₁) (q z₂) (q y₃) (q y₁) * sixVol (q z₁) (q z₂) (q y₁) (q y₂) < 0 := by
    rw [Finset.eventually_all]; intro t ht
    rw [Finset.eventually_all]; intro y₁ hy₁
    rw [Finset.eventually_all]; intro y₂ hy₂
    rw [Finset.eventually_all]; intro y₃ hy₃
    by_cases hteq : t = {y₁, y₂, y₃} ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃
    · have hinner : ∀ᶠ q in nhds p,
          ∀ e ∈ edges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
            0 < sixVol (q y₁) (q y₂) (q y₃) (q z₁) * sixVol (q y₁) (q y₂) (q y₃) (q z₂) ∨
            sixVol (q z₁) (q z₂) (q y₁) (q y₂) * sixVol (q z₁) (q z₂) (q y₂) (q y₃) < 0 ∨
            sixVol (q z₁) (q z₂) (q y₂) (q y₃) * sixVol (q z₁) (q z₂) (q y₃) (q y₁) < 0 ∨
            sixVol (q z₁) (q z₂) (q y₃) (q y₁) * sixVol (q z₁) (q z₂) (q y₁) (q y₂) < 0 := by
        rw [Finset.eventually_all]; intro e he
        rw [Finset.eventually_all]; intro z₁ hz₁
        rw [Finset.eventually_all]; intro z₂ hz₂
        by_cases heeq : e = {z₁, z₂} ∧ z₁ ≠ z₂ ∧ Disjoint t e
        · have hp := h.1 t ht y₁ hy₁ y₂ hy₂ y₃ hy₃ hteq.1 hteq.2.1 hteq.2.2.1 hteq.2.2.2
            e he z₁ hz₁ z₂ hz₂ heeq.1 heeq.2.1 heeq.2.2
          have hopen : ∀ᶠ q in nhds p,
              0 < sixVol (q y₁) (q y₂) (q y₃) (q z₁) * sixVol (q y₁) (q y₂) (q y₃) (q z₂) ∨
              sixVol (q z₁) (q z₂) (q y₁) (q y₂) * sixVol (q z₁) (q z₂) (q y₂) (q y₃) < 0 ∨
              sixVol (q z₁) (q z₂) (q y₂) (q y₃) * sixVol (q z₁) (q z₂) (q y₃) (q y₁) < 0 ∨
              sixVol (q z₁) (q z₂) (q y₃) (q y₁) * sixVol (q z₁) (q z₂) (q y₁) (q y₂) < 0 := by
            rcases hp with hd | h12 | h23 | h31
            · exact (continuousAt_const.eventually_lt
                ((continuous_sixVol_eval y₁ y₂ y₃ z₁).mul
                  (continuous_sixVol_eval y₁ y₂ y₃ z₂)).continuousAt hd).mono
                fun q hq ↦ Or.inl hq
            · exact (((continuous_sixVol_eval z₁ z₂ y₁ y₂).mul
                (continuous_sixVol_eval z₁ z₂ y₂ y₃)).continuousAt.eventually_lt
                continuousAt_const h12).mono fun q hq ↦ Or.inr (Or.inl hq)
            · exact (((continuous_sixVol_eval z₁ z₂ y₂ y₃).mul
                (continuous_sixVol_eval z₁ z₂ y₃ y₁)).continuousAt.eventually_lt
                continuousAt_const h23).mono fun q hq ↦ Or.inr (Or.inr (Or.inl hq))
            · exact (((continuous_sixVol_eval z₁ z₂ y₃ y₁).mul
                (continuous_sixVol_eval z₁ z₂ y₁ y₂)).continuousAt.eventually_lt
                continuousAt_const h31).mono fun q hq ↦ Or.inr (Or.inr (Or.inr hq))
          exact hopen.mono fun q hq _ _ _ ↦ hq
        · exact Filter.Eventually.of_forall fun q h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ heeq
      exact hinner.mono fun q hq _ _ _ _ ↦ hq
    · exact Filter.Eventually.of_forall fun q h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ hteq
  have h2 : ∀ᶠ q in nhds p,
      ∀ t ∈ tris, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
        y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ e ∈ edges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
          sixVol (q y₁) (q y₂) (q y₃) (q w) ≠ 0 := by
    rw [Finset.eventually_all]; intro t ht
    rw [Finset.eventually_all]; intro y₁ hy₁
    rw [Finset.eventually_all]; intro y₂ hy₂
    rw [Finset.eventually_all]; intro y₃ hy₃
    by_cases hteq : t = {y₁, y₂, y₃} ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃
    · have hinner : ∀ᶠ q in nhds p,
          ∀ e ∈ edges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
            sixVol (q y₁) (q y₂) (q y₃) (q w) ≠ 0 := by
        rw [Finset.eventually_all]; intro e he
        rw [Finset.eventually_all]; intro w hw
        by_cases heeq : e = {y₁, w} ∧ y₁ ≠ w ∧ w ∉ t
        · have hp := h.2 t ht y₁ hy₁ y₂ hy₂ y₃ hy₃ hteq.1 hteq.2.1 hteq.2.2.1 hteq.2.2.2
            e he w hw heeq.1 heeq.2.1 heeq.2.2
          have hopen := (continuous_sixVol_eval y₁ y₂ y₃ w).continuousAt.eventually_ne hp
          exact hopen.mono fun q hq _ _ _ ↦ hq
        · exact Filter.Eventually.of_forall fun q h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ heeq
      exact hinner.mono fun q hq _ _ _ _ ↦ hq
    · exact Filter.Eventually.of_forall fun q h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ hteq
  exact h1.and h2

private lemma exists_sixVol_ne_zero_of_affineIndependent
    {y₁ y₂ y₃ : EuclideanSpace ℝ (Fin 3)} (haff : AffineIndependent ℝ ![y₁, y₂, y₃]) :
    ∃ z : EuclideanSpace ℝ (Fin 3), sixVol y₁ y₂ y₃ z ≠ 0 := by
  let u := y₂ - y₁
  let v := y₃ - y₁
  let c : EuclideanSpace ℝ (Fin 3) :=
    !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  refine ⟨y₁ + c, ?_⟩
  have hval : sixVol y₁ y₂ y₃ (y₁ + c) = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    simp only [sixVol_def, PiLp.add_apply, add_sub_cancel_left]
    have hc0 : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
    have hc1 : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
    have hc2 : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
    have hu0 : u 0 = y₂ 0 - y₁ 0 := rfl
    have hu1 : u 1 = y₂ 1 - y₁ 1 := rfl
    have hu2 : u 2 = y₂ 2 - y₁ 2 := rfl
    have hv0 : v 0 = y₃ 0 - y₁ 0 := rfl
    have hv1 : v 1 = y₃ 1 - y₁ 1 := rfl
    have hv2 : v 2 = y₃ 2 - y₁ 2 := rfl
    rw [hc0, hc1, hc2, hu0, hu1, hu2, hv0, hv1, hv2]
    ring
  intro h0
  rw [hval] at h0
  have hc_zero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![y₁, y₂, y₃] 0] at haff
  have hli : LinearIndependent ℝ ![u, v] := by
    let e : {x : Fin 3 // x ≠ 0} ≃ Fin 2 :=
      { toFun := fun x ↦ ⟨x.1.val - 1, by omega⟩
        invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        left_inv := fun x ↦ by
          ext; have := x.2; have : x.1.val ≠ 0 := fun h ↦ this (Fin.ext h); simp; omega
        right_inv := fun i ↦ by ext; simp }
    refine (linearIndependent_equiv' e (f := ![u, v])
      (g := fun i : {x : Fin 3 // x ≠ 0} ↦ ![y₁, y₂, y₃] i -ᵥ ![y₁, y₂, y₃] 0) ?_).mp haff
    ext ⟨i, hi⟩ j
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
  rw [LinearIndependent.pair_iff] at hli
  have hu_ne : u ≠ 0 := fun hu ↦ by
    have := (hli 1 0 (by simp [hu])).1
    norm_num at this
  have hex : ∃ j : Fin 3, u j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (by ext i; exact hall i)
  obtain ⟨j, hj⟩ := hex
  have hcomb : v j • u + (-u j) • v = 0 := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := hc_zero.1
    have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := hc_zero.2.1
    have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := hc_zero.2.2
    fin_cases j <;> fin_cases i <;> dsimp
    · ring
    · linear_combination -hc2
    · linear_combination hc1
    · linear_combination hc2
    · ring
    · linear_combination -hc0
    · linear_combination -hc1
    · linear_combination hc0
    · ring
  have hzero := (hli (v j) (-u j) hcomb).2
  exact hj (neg_eq_zero.mp hzero)

/-- Equivalence between affine independence on a `3`-element finset and on `![p y₁, p y₂, p y₃]`. -/
theorem affineIndependent_finset_of_triple {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {t : Finset V} {y₁ y₂ y₃ : V}
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) (ht : t = {y₁, y₂, y₃}) :
    AffineIndependent ℝ (fun v : t ↦ p v.1) ↔ AffineIndependent ℝ ![p y₁, p y₂, p y₃] := by
  let e : t ≃ Fin 3 :=
    { toFun := fun v ↦ if v.1 = y₁ then 0 else if v.1 = y₂ then 1 else 2
      invFun := fun i ↦ match i.1 with
        | 0 => ⟨y₁, by simp [ht]⟩
        | 1 => ⟨y₂, by simp [ht]⟩
        | _ => ⟨y₃, by simp [ht]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rw [ht] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · simp
        · simp [hy12.symm]
        · simp [hy13.symm, hy23.symm]
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hy12.symm]
        · simp [hy13.symm, hy23.symm] }
  have hcomp : ![p y₁, p y₂, p y₃] ∘ e = fun v : t ↦ p v.1 := by
    ext ⟨v, hv⟩ i
    rw [ht] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [e]
    · simp [e, hy12.symm]
    · simp [e, hy13.symm, hy23.symm]
  rw [← hcomp]
  exact affineIndependent_equiv e

/-- Open stability of embeddedness: if `K` is covered by `3`-vertex triangles `tris` that are
affinely independent at `p` and satisfy `IsStep34Certified`, then every sufficiently close vertex
placement `q` also has no self-intersections. -/
theorem eventually_hasNoSelfIntersections {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {tris : Finset (Finset V)}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcov : ∀ σ ∈ K, ∃ t ∈ tris, σ ⊆ t)
    (htri : ∀ t ∈ tris, t.card = 3)
    (haff : ∀ t ∈ tris, AffineIndependent ℝ (fun v : t ↦ p v.1))
    (hcert : IsStep34Certified tris (edgesOfTriangles tris) p) :
    ∀ᶠ q in nhds p, HasNoSelfIntersections K q := by
  have hev_cert := eventually_isStep34Certified hcert
  have hev_aff : ∀ᶠ q in nhds p, ∀ t ∈ tris, AffineIndependent ℝ (fun v : t ↦ q v.1) := by
    rw [Finset.eventually_all]
    intro t ht
    obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, ht_eq⟩ := Finset.card_eq_three.mp (htri t ht)
    have haff3 : AffineIndependent ℝ ![p y₁, p y₂, p y₃] :=
      (affineIndependent_finset_of_triple hy12 hy13 hy23 ht_eq).mp (haff t ht)
    obtain ⟨z, hz⟩ := exists_sixVol_ne_zero_of_affineIndependent haff3
    have hcont : Continuous (fun q : V → EuclideanSpace ℝ (Fin 3) ↦
        sixVol (q y₁) (q y₂) (q y₃) z) := by
      have hc : ∀ v : V, ∀ i : Fin 3,
          Continuous (fun q : V → EuclideanSpace ℝ (Fin 3) ↦ q v i) := fun v i ↦
        (EuclideanSpace.proj i).continuous.comp (continuous_apply v)
      simp only [sixVol_def]
      fun_prop
    refine (hcont.continuousAt.eventually_ne hz).mono fun q hq ↦ ?_
    exact (affineIndependent_finset_of_triple hy12 hy13 hy23 ht_eq).mpr
      (affineIndependent_three_of_sixVol_ne_zero hq)
  exact (hev_cert.and hev_aff).mono fun q ⟨hq_cert, hq_aff⟩ ↦
    hasNoSelfIntersections_of_isStep34Certified hcov htri hq_aff hq_cert

/-- Sign invariance (up to global sign) of `sixVol` under permuting the first three vertices. -/
theorem sixVol_perm3_sign_eq {V : Type*} [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 3)) {a b c y₁ y₂ y₃ : V}
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (heq : ({y₁, y₂, y₃} : Finset V) = {a, b, c}) :
    (∀ z : EuclideanSpace ℝ (Fin 3),
      sixVol (p y₁) (p y₂) (p y₃) z = sixVol (p a) (p b) (p c) z) ∨
    (∀ z : EuclideanSpace ℝ (Fin 3),
      sixVol (p y₁) (p y₂) (p y₃) z = -sixVol (p a) (p b) (p c) z) := by
  have hy1 : y₁ = a ∨ y₁ = b ∨ y₁ = c := by
    have : y₁ ∈ ({a, b, c} : Finset V) := heq ▸ by simp
    simpa using this
  have hy2 : y₂ = a ∨ y₂ = b ∨ y₂ = c := by
    have : y₂ ∈ ({a, b, c} : Finset V) := heq ▸ by simp
    simpa using this
  have hy3 : y₃ = a ∨ y₃ = b ∨ y₃ = c := by
    have : y₃ ∈ ({a, b, c} : Finset V) := heq ▸ by simp
    simpa using this
  have h12 : ∀ x₀ x₁ x₂ z, sixVol x₁ x₀ x₂ z = -sixVol x₀ x₁ x₂ z := fun x₀ x₁ x₂ z ↦ by
    simp only [sixVol_def]; ring
  have h23 : ∀ x₀ x₁ x₂ z, sixVol x₀ x₂ x₁ z = -sixVol x₀ x₁ x₂ z := fun x₀ x₁ x₂ z ↦ by
    simp only [sixVol_def]; ring
  have hcyc : ∀ x₀ x₁ x₂ z, sixVol x₁ x₂ x₀ z = sixVol x₀ x₁ x₂ z := fun x₀ x₁ x₂ z ↦ by
    simp only [sixVol_def]; ring
  have hswap13 : ∀ x₀ x₁ x₂ z, sixVol x₂ x₁ x₀ z = -sixVol x₀ x₁ x₂ z := fun x₀ x₁ x₂ z ↦ by
    simp only [sixVol_def]; ring
  rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl <;>
    rcases hy3 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hy12
    | exact absurd rfl hy13
    | exact absurd rfl hy23
    | exact Or.inl (fun _ ↦ rfl)
    | exact Or.inr (fun z ↦ h23 _ _ _ z)
    | exact Or.inr (fun z ↦ h12 _ _ _ z)
    | exact Or.inl (fun z ↦ hcyc _ _ _ z)
    | exact Or.inl (fun z ↦ (hcyc _ _ _ z).symm)
    | exact Or.inr (fun z ↦ hswap13 _ _ _ z)

end CertificationAndOpenStability

end FlexibleDihedralAngles
