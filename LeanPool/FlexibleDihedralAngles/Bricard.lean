/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/Bricard.lean`.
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
public import LeanPool.FlexibleDihedralAngles.PolyhedralSurface

/-!
# Bricard Octahedra of Type 1 and Non-Constancy of Dihedral Angles

Line-symmetric $180^{\circ}$ geometry of Bricard octahedra of type 1, the four-point Euclidean
distance uniqueness principle in $\mathbb{R}^3$, two-tetrahedra rigidity propagation across a
nondegenerate shared triangle, and the non-constancy of all diagonals and all dihedral angles
during any flex of an octahedron whose dihedral angles avoid $0$ and $\pi$, proved under standard
Lean axioms.

## Main declarations

* `halfTurnPoint`, `halfTurnLinearIsometry`, `halfTurnIsometry`: $180^{\circ}$ spatial rotation
  around a line in $\mathbb{R}^3$ bundled as a linear and affine isometric equivalence, together
  with axis fixed-point, midpoint-on-axis, and orthogonal-chord swap laws.
* `bricard_midpoint_line_orth`, `bricard_quad_halfTurn_swap`,
  `bricard_quad_halfTurn_swap_of_midpoint_eq`, `exists_halfTurn_axis_of_bricard_quad`:
  perpendicularity of the midpoint-connecting line to both diagonals of an opposite-equal spatial
  quadrilateral $A_1B_1A_2B_2$ and its $180^{\circ}$ symmetry swapping $A_1 \leftrightarrow A_2$
  and $B_1 \leftrightarrow B_2$.
* `bricardOppositeVertex`, `dist_bricardOppositeVertex`, `bricardType1Pos`,
  `bricardType1Pos_opp_edges_eq`, `image_polyhedronSet_bricardType1Pos`: constructive vertex and
  octahedron builders for Bricard octahedra of type 1, opposite-edge length equalities, and
  $180^{\circ}$ polyhedral surface symmetry.
* `eq_of_dist_eq_four_affineIndependent`: a point in $\mathbb{R}^3$ is uniquely determined by its
  distances to four affinely independent points.
* `dist_const_of_dist_to_affIndep_triangle_const`: continuous rigidity propagation of apex-to-apex
  distance across an affinely independent shared triangle.
* `bricard_all_diagonals_change`, `lemma1_bricard_all_dihedral_angles_change`: during any flex of a
  nondegenerate octahedron in $\mathbb{R}^3$ whose initial dihedral angles are neither $0$ nor
  $\pi$, every diagonal length and every dihedral angle changes.

## Source correspondence

- `alex_volok_eng.tex` (`arXiv:2406.14147v2`): Section 2, Bricard octahedron of type 1, Lemma 1,
  and Section 8 Bricard diagonal corollary.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace FlexibleDihedralAngles

/-! ### 1. Spatial $180^{\circ}$ Half-Turn Around an Axis Line -/

section HalfTurn

/-- The $180^{\circ}$ spatial rotation (half-turn) of $x \in \mathbb{R}^3$ around the line through
$m$ in direction $u$. -/
noncomputable def halfTurnPoint (m u x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  m + (2 * (⟪x - m, u⟫_ℝ / ‖u‖ ^ 2)) • u - (x - m)

/-- Explicit vector formula for `halfTurnPoint`. -/
theorem halfTurnPoint_def (m u x : EuclideanSpace ℝ (Fin 3)) :
    halfTurnPoint m u x = m + (2 * (⟪x - m, u⟫_ℝ / ‖u‖ ^ 2)) • u - (x - m) :=
  rfl

@[simp, grind =]
theorem halfTurnPoint_base (m u : EuclideanSpace ℝ (Fin 3)) :
    halfTurnPoint m u m = m := by
  simp [halfTurnPoint_def]

/-- Evaluating `halfTurnPoint m u` twice returns the original point whenever $u \ne 0$. -/
@[simp, grind =]
theorem halfTurnPoint_apply_self {m u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurnPoint m u (halfTurnPoint m u x) = x := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hsub : halfTurnPoint m u x - m =
      (2 * (⟪x - m, u⟫_ℝ / ‖u‖ ^ 2)) • u - (x - m) := by
    rw [halfTurnPoint_def]
    abel
  have hinner : ⟪halfTurnPoint m u x - m, u⟫_ℝ = ⟪x - m, u⟫_ℝ := by
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmul : 2 * (⟪x - m, u⟫_ℝ / ‖u‖ ^ 2) * ‖u‖ ^ 2 = 2 * ⟪x - m, u⟫_ℝ := by
      rw [mul_assoc, div_mul_cancel₀ _ hnsq]
    linarith
  rw [halfTurnPoint_def, hinner, hsub]
  abel

/-- The linear $180^{\circ}$ rotation map $v \mapsto \frac{2\langle v, u\rangle}{\|u\|^2} u - v$ in
$\mathbb{R}^3$. -/
noncomputable def halfTurnLinearMap (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) • u - v
  map_add' v₁ v₂ := by rw [inner_add_left, add_div, mul_add, add_smul]; abel
  map_smul' r v := by
    simp only [RingHom.id_apply, real_inner_smul_left]
    have hr : 2 * (r * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) = r * (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) := by ring
    rw [hr, mul_smul, smul_sub]

/-- Explicit vector formula for `halfTurnLinearMap`. -/
theorem halfTurnLinearMap_def (u v : EuclideanSpace ℝ (Fin 3)) :
    halfTurnLinearMap u v = (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) • u - v := rfl

@[simp, grind =] theorem halfTurnLinearMap_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    halfTurnLinearMap u v = (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) • u - v := rfl

/-- Norm preservation of `halfTurnLinearMap u` when $u \ne 0$. -/
theorem norm_halfTurnLinearMap {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖halfTurnLinearMap u v‖ = ‖v‖ := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [halfTurnLinearMap_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_comm v u]
  have hcancel : (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) ^ 2 * ‖u‖ ^ 2 -
      2 * (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2) * ⟪v, u⟫_ℝ) = 0 := by field_simp [hnsq]; ring
  linarith

/-- Self-composition of `halfTurnLinearMap u` is the identity when $u \ne 0$. -/
theorem halfTurnLinearMap_comp_self {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (halfTurnLinearMap u).comp (halfTurnLinearMap u) = LinearMap.id :=
  LinearMap.ext fun v ↦ by simpa [halfTurnPoint_def] using halfTurnPoint_apply_self (m := 0) hu v

/-- The linear $180^{\circ}$ rotation around $\mathbb{R} \cdot u$ in $\mathbb{R}^3$ ($u \ne 0$),
bundled as a linear isometric equivalence. -/
noncomputable def halfTurnLinearIsometry (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.mk
    (LinearEquiv.ofLinearMap (halfTurnLinearMap u) (halfTurnLinearMap u)
      (halfTurnLinearMap_comp_self hu) (halfTurnLinearMap_comp_self hu))
    (norm_halfTurnLinearMap hu)

@[simp, grind =] theorem halfTurnLinearIsometry_apply (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    halfTurnLinearIsometry u hu v = (2 * (⟪v, u⟫_ℝ / ‖u‖ ^ 2)) • u - v := rfl
@[simp, grind =] theorem halfTurnLinearIsometry_symm (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    (halfTurnLinearIsometry u hu).symm = halfTurnLinearIsometry u hu := rfl

/-- The $180^{\circ}$ half-turn around the line $m + \mathbb{R} \cdot u$ ($u \ne 0$) bundled as an
affine isometric equivalence of $\mathbb{R}^3$. -/
noncomputable def halfTurnIsometry (m u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineIsometryEquiv.mk' (halfTurnPoint m u) (halfTurnLinearIsometry u hu) m fun x ↦ by
    rw [halfTurnPoint_base, halfTurnLinearIsometry_apply, halfTurnPoint_def, vsub_eq_sub,
      vadd_eq_add]; abel

@[simp, grind =] theorem halfTurnIsometry_apply (m u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) : halfTurnIsometry m u hu x = halfTurnPoint m u x := rfl

@[simp, grind =] theorem halfTurnIsometry_symm (m u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    (halfTurnIsometry m u hu).symm = halfTurnIsometry m u hu :=
  AffineIsometryEquiv.ext fun x ↦
    (halfTurnIsometry m u hu).symm_apply_eq.mpr (halfTurnPoint_apply_self hu x).symm

/-- The $180^{\circ}$ half-turn preserves Euclidean distances whenever $u \ne 0$. -/
@[simp, grind =]
theorem dist_halfTurnPoint {m u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (halfTurnPoint m u x) (halfTurnPoint m u y) = dist x y :=
  (halfTurnIsometry m u hu).dist_map x y

/-- Every point $m + c \cdot u$ on the rotation axis is fixed by `halfTurnPoint m u` ($u \ne 0$). -/
@[simp, grind =]
theorem halfTurnPoint_mem_axis {m u : EuclideanSpace ℝ (Fin 3)} (c : ℝ) (hu : u ≠ 0) :
    halfTurnPoint m u (m + c • u) = m + c • u := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [halfTurnPoint_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ c hnsq, two_mul, add_smul]
  abel

/-- A displacement $v$ orthogonal to $u$ from $m$ is negated by `halfTurnPoint m u`. -/
theorem halfTurnPoint_add_of_orth {m u v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪v, u⟫_ℝ = 0) :
    halfTurnPoint m u (m + v) = m - v := by
  rw [halfTurnPoint_def, add_sub_cancel_left, hv, zero_div, mul_zero, zero_smul, add_zero]

/-- The midpoint of any point $x$ and its $180^{\circ}$ image `halfTurnPoint m u x` equals the
orthogonal projection of $x$ onto the axis line through $m$ in direction $u$. -/
theorem midpoint_halfTurnPoint (m u x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) • (halfTurnPoint m u x + x) = m + (⟪x - m, u⟫_ℝ / ‖u‖ ^ 2) • u := by
  rw [halfTurnPoint_def]
  module

/-- The midpoint of $x$ and `halfTurnPoint m u x` lies on the axis line $m + \mathbb{R} \cdot u$. -/
theorem midpoint_halfTurnPoint_sub_mem_span (m u x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) • (halfTurnPoint m u x + x) - m ∈ ℝ ∙ u := by
  rw [midpoint_halfTurnPoint, add_sub_cancel_left]
  exact Submodule.mem_span_singleton.mpr ⟨⟪x - m, u⟫_ℝ / ‖u‖ ^ 2, rfl⟩

/-- If the midpoint of $a_1$ and $a_2$ lies on the line $m + \mathbb{R} \cdot u$ ($u \ne 0$) and
the chord $a_1 - a_2$ is orthogonal to $u$, then `halfTurnPoint m u` exchanges $a_1$ and $a_2$. -/
theorem halfTurnPoint_swap_of_midpoint_orth {m u a₁ a₂ : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) (hm : (1 / 2 : ℝ) • (a₁ + a₂) - m ∈ ℝ ∙ u)
    (horth : ⟪a₁ - a₂, u⟫_ℝ = 0) :
    halfTurnPoint m u a₁ = a₂ ∧ halfTurnPoint m u a₂ = a₁ := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hdecomp : a₁ - m = c • u + (1 / 2 : ℝ) • (a₁ - a₂) := by
    calc a₁ - m
        = ((1 / 2 : ℝ) • (a₁ + a₂) - m) + (1 / 2 : ℝ) • (a₁ - a₂) := by module
      _ = c • u + (1 / 2 : ℝ) • (a₁ - a₂) := by rw [hc]
  have hproj : ⟪a₁ - m, u⟫_ℝ / ‖u‖ ^ 2 = c := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, horth, mul_zero, add_zero, mul_div_cancel_right₀ c hnsq]
  have h1 : halfTurnPoint m u a₁ = a₂ := by
    rw [halfTurnPoint_def, hproj, hdecomp]
    calc m + (2 * c) • u - (c • u + (1 / 2 : ℝ) • (a₁ - a₂))
        = (m + c • u) - (1 / 2 : ℝ) • (a₁ - a₂) := by module
      _ = (1 / 2 : ℝ) • (a₁ + a₂) - (1 / 2 : ℝ) • (a₁ - a₂) := by rw [hc]; abel
      _ = a₂ := by module
  exact ⟨h1, by rw [← h1, halfTurnPoint_apply_self hu]⟩

end HalfTurn

/-! ### 2. Bricard Octahedra of Type 1 and Four-Point Distance Uniqueness -/

section BricardType1

private lemma exists_unit_orth_two (u v : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ ⟪u, n⟫_ℝ = 0 ∧ ⟪v, n⟫_ℝ = 0 := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 3)) := {u, v}
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (F : Set _)
  have hrankS : Module.finrank ℝ S ≤ 2 :=
    (finrank_span_finset_le_card F).trans Finset.card_le_two
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have h3 : Module.finrank ℝ S = 3 := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have horth_ne_bot : Sᗮ ≠ ⊥ := fun hbot ↦ by
    have hcod := S.isCompl_orthogonal.codisjoint
    rw [hbot, codisjoint_bot] at hcod
    exact hne_top hcod
  obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have huw : ⟪u, w⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp [F])) hwS
  have hvw : ⟪v, w⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp [F])) hwS
  exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwnorm],
    by rw [inner_smul_right, huw, mul_zero], by rw [inner_smul_right, hvw, mul_zero]⟩

/-- In a spatial quadrilateral $a_1 b_1 a_2 b_2$ with equal opposite side lengths
$|a_1 b_1| = |a_2 b_2|$ and $|b_1 a_2| = |b_2 a_1|$, each midpoint $n_B = \frac{1}{2}(b_1 + b_2)$
and $n_A = \frac{1}{2}(a_1 + a_2)$ is equidistant from the opposite pair of vertices. -/
theorem dist_midpoint_eq_of_bricard_quad {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁) :
    dist a₁ ((1 / 2 : ℝ) • (b₁ + b₂)) = dist a₂ ((1 / 2 : ℝ) • (b₁ + b₂)) ∧
      dist b₁ ((1 / 2 : ℝ) • (a₁ + a₂)) = dist b₂ ((1 / 2 : ℝ) • (a₁ + a₂)) := by
  have aux : ∀ {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin 3)},
      dist x₁ y₁ = dist x₂ y₂ → dist y₁ x₂ = dist y₂ x₁ →
      dist x₁ ((1 / 2 : ℝ) • (y₁ + y₂)) = dist x₂ ((1 / 2 : ℝ) • (y₁ + y₂)) := by
    intro x₁ y₁ x₂ y₂ hd1 hd2
    let nY := (1 / 2 : ℝ) • (y₁ + y₂)
    have hsq1 : ‖x₁ - y₁‖ ^ 2 = ‖x₂ - y₂‖ ^ 2 := by simp only [← dist_eq_norm, hd1]
    have hsq2 : ‖x₁ - y₂‖ ^ 2 = ‖x₂ - y₁‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x₁ y₂, ← hd2, dist_comm]
    have hmed : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖x - y₁‖ ^ 2 + ‖x - y₂‖ ^ 2 =
          2 * ‖x - nY‖ ^ 2 + 2 * ‖(1 / 2 : ℝ) • (y₁ - y₂)‖ ^ 2 := by
      intro x
      have e1 : x - y₁ = (x - nY) - (1 / 2 : ℝ) • (y₁ - y₂) := by dsimp [nY]; module
      have e2 : x - y₂ = (x - nY) + (1 / 2 : ℝ) • (y₁ - y₂) := by dsimp [nY]; module
      rw [e1, e2, norm_sub_sq_real, norm_add_sq_real]; ring
    have heq_sq : ‖x₁ - nY‖ ^ 2 = ‖x₂ - nY‖ ^ 2 := by
      have hsum : ‖x₁ - y₁‖ ^ 2 + ‖x₁ - y₂‖ ^ 2 = ‖x₂ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2 := by linarith
      rw [hmed x₁, hmed x₂] at hsum; linarith
    rwa [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ⟨aux h1 h2, aux (by rw [dist_comm b₁ a₁, h1, dist_comm])
    (by rw [dist_comm a₁ b₂, ← h2, dist_comm])⟩

/-- Midpoint-line perpendicularity: if a spatial quadrilateral $a_1 b_1 a_2 b_2$ in $\mathbb{R}^3$
satisfies $|a_1 b_1| = |a_2 b_2|$ and $|b_1 a_2| = |b_2 a_1|$, then the vector connecting the
midpoints $n_A = \frac{1}{2}(a_1 + a_2)$ and $n_B = \frac{1}{2}(b_1 + b_2)$ is orthogonal to both
diagonals $a_1 - a_2$ and $b_1 - b_2$. -/
theorem bricard_midpoint_line_orth {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁) :
    ⟪a₁ - a₂, (1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)⟫_ℝ = 0 ∧
      ⟪b₁ - b₂, (1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)⟫_ℝ = 0 := by
  obtain ⟨hdA, hdB⟩ := dist_midpoint_eq_of_bricard_quad h1 h2
  let nA := (1 / 2 : ℝ) • (a₁ + a₂); let nB := (1 / 2 : ℝ) • (b₁ + b₂)
  have horth : ∀ {x₁ x₂ mX mY : EuclideanSpace ℝ (Fin 3)},
      mX = (1 / 2 : ℝ) • (x₁ + x₂) → dist x₁ mY = dist x₂ mY → ⟪x₁ - x₂, mY - mX⟫_ℝ = 0 := by
    intro x₁ x₂ mX mY hmX hd
    have hsq : ‖x₁ - mY‖ ^ 2 = ‖x₂ - mY‖ ^ 2 := by simp only [← dist_eq_norm, hd]
    have e1 : x₁ - mY = (1 / 2 : ℝ) • (x₁ - x₂) - (mY - mX) := by rw [hmX]; module
    have e2 : x₂ - mY = -((1 / 2 : ℝ) • (x₁ - x₂)) - (mY - mX) := by rw [hmX]; module
    rw [e1, e2, norm_sub_sq_real ((1 / 2 : ℝ) • (x₁ - x₂)),
      norm_sub_sq_real (-((1 / 2 : ℝ) • (x₁ - x₂))), norm_neg, inner_neg_left,
      real_inner_smul_left] at hsq; linarith
  have hB' : ⟪b₁ - b₂, nA - nB⟫_ℝ = 0 := horth rfl hdB
  exact ⟨horth rfl hdA,
    by rw [show nB - nA = -(nA - nB) from by abel, inner_neg_right, hB', neg_zero]⟩

/-- Half-turn quadrilateral symmetry for distinct midpoints: if $|a_1 b_1| = |a_2 b_2|$,
$|b_1 a_2| = |b_2 a_1|$, and the midpoints $n_A = \frac{1}{2}(a_1 + a_2)$ and
$n_B = \frac{1}{2}(b_1 + b_2)$ are distinct, then the $180^{\circ}$ rotation around the line
$\lambda = n_A n_B$ exchanges $a_1 \leftrightarrow a_2$ and $b_1 \leftrightarrow b_2$. -/
theorem bricard_quad_halfTurn_swap {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁)
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (b₁ + b₂)) :
    (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) a₁ = a₂ ∧
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) a₂ = a₁) ∧
    (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) b₁ = b₂ ∧
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) b₂ = b₁) := by
  have hu : (1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂) ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨horthA, horthB⟩ := bricard_midpoint_line_orth h1 h2
  refine ⟨halfTurnPoint_swap_of_midpoint_orth hu (by simp) horthA,
    halfTurnPoint_swap_of_midpoint_orth hu (Submodule.mem_span_singleton_self _) horthB⟩

/-- Half-turn quadrilateral symmetry for coincident midpoints: when $n_A$ and $n_B$ coincide and
$u \ne 0$ is orthogonal to both $a_1 - a_2$ and $b_1 - b_2$, the $180^{\circ}$ rotation around the
line through $n_A$ in direction $u$ exchanges $a_1 \leftrightarrow a_2$ and
$b_1 \leftrightarrow b_2$. -/
theorem bricard_quad_halfTurn_swap_of_midpoint_eq {a₁ b₁ a₂ b₂ u : EuclideanSpace ℝ (Fin 3)}
    (hm : (1 / 2 : ℝ) • (a₁ + a₂) = (1 / 2 : ℝ) • (b₁ + b₂)) (hu : u ≠ 0)
    (ha : ⟪a₁ - a₂, u⟫_ℝ = 0) (hb : ⟪b₁ - b₂, u⟫_ℝ = 0) :
    (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u a₁ = a₂ ∧
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u a₂ = a₁) ∧
    (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u b₁ = b₂ ∧
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u b₂ = b₁) :=
  ⟨halfTurnPoint_swap_of_midpoint_orth hu (by simp) ha,
    halfTurnPoint_swap_of_midpoint_orth hu (by rw [← hm, sub_self]; exact Submodule.zero_mem _) hb⟩

/-- Unconditional existence of a $180^{\circ}$ symmetry axis $\lambda$ for any spatial
quadrilateral $a_1 b_1 a_2 b_2$ in $\mathbb{R}^3$ with $|a_1 b_1| = |a_2 b_2|$ and
$|b_1 a_2| = |b_2 a_1|$ (covering both $n_A \ne n_B$ and $n_A = n_B$). -/
theorem exists_halfTurn_axis_of_bricard_quad {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁) :
    ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
      (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u a₁ = a₂ ∧
        halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u a₂ = a₁) ∧
      (halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u b₁ = b₂ ∧
        halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂)) u b₂ = b₁) := by
  by_cases hne : (1 / 2 : ℝ) • (a₁ + a₂) = (1 / 2 : ℝ) • (b₁ + b₂)
  · obtain ⟨u, hu1, ha, hb⟩ := exists_unit_orth_two (a₁ - a₂) (b₁ - b₂)
    have hu0 : u ≠ 0 := by
      intro h0
      simp [h0] at hu1
    exact ⟨u, hu0, bricard_quad_halfTurn_swap_of_midpoint_eq hne hu0 ha hb⟩
  · exact ⟨(1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂),
      sub_ne_zero.mpr (Ne.symm hne), bricard_quad_halfTurn_swap h1 h2 hne⟩

/-- Constructive opposite-vertex builder for a Bricard octahedron of type 1: given an
opposite-equal spatial quadrilateral $a_1 c_1 a_2 c_2$ with distinct diagonal midpoints and a fifth
vertex $b_2$, this returns the $180^{\circ}$ image $b_1$ of $b_2$ across the midpoint line joining
$\frac{1}{2}(a_1 + a_2)$ and $\frac{1}{2}(c_1 + c_2)$. -/
noncomputable def bricardOppositeVertex (a₁ a₂ c₁ c₂ b₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
    ((1 / 2 : ℝ) • (c₁ + c₂) - (1 / 2 : ℝ) • (a₁ + a₂)) b₂

/-- Explicit formula for `bricardOppositeVertex` via `halfTurnPoint`. -/
theorem bricardOppositeVertex_def (a₁ a₂ c₁ c₂ b₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardOppositeVertex a₁ a₂ c₁ c₂ b₂ =
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (c₁ + c₂) - (1 / 2 : ℝ) • (a₁ + a₂)) b₂ :=
  rfl

/-- Applying `bricardOppositeVertex` twice recovers $b_2$ when the diagonal midpoints are
distinct. -/
@[grind =]
theorem bricardOppositeVertex_involutive {a₁ a₂ c₁ c₂ : EuclideanSpace ℝ (Fin 3)}
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (c₁ + c₂))
    (b₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardOppositeVertex a₁ a₂ c₁ c₂ (bricardOppositeVertex a₁ a₂ c₁ c₂ b₂) = b₂ :=
  halfTurnPoint_apply_self (sub_ne_zero.mpr hne.symm) b₂

/-- When $a_1 c_1 a_2 c_2$ has equal opposite edge lengths ($|a_1 c_1| = |a_2 c_2|$ and
$|a_1 c_2| = |a_2 c_1|$) and distinct diagonal midpoints, the vertex
$b_1 = \mathrm{bricardOppositeVertex}(a_1, a_2, c_1, c_2, b_2)$ automatically satisfies all four
opposite-edge length equalities $|b_1 a_1| = |b_2 a_2|$, $|b_1 a_2| = |b_2 a_1|$,
$|b_1 c_1| = |b_2 c_2|$, and $|b_1 c_2| = |b_2 c_1|$. -/
theorem dist_bricardOppositeVertex {a₁ a₂ c₁ c₂ b₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ c₁ = dist a₂ c₂) (h2 : dist a₁ c₂ = dist a₂ c₁)
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (c₁ + c₂)) :
    dist (bricardOppositeVertex a₁ a₂ c₁ c₂ b₂) a₁ = dist b₂ a₂ ∧
      dist (bricardOppositeVertex a₁ a₂ c₁ c₂ b₂) a₂ = dist b₂ a₁ ∧
      dist (bricardOppositeVertex a₁ a₂ c₁ c₂ b₂) c₁ = dist b₂ c₂ ∧
      dist (bricardOppositeVertex a₁ a₂ c₁ c₂ b₂) c₂ = dist b₂ c₁ := by
  let nA := (1 / 2 : ℝ) • (a₁ + a₂)
  let u := (1 / 2 : ℝ) • (c₁ + c₂) - nA
  have h2' : dist c₁ a₂ = dist c₂ a₁ := by rw [dist_comm c₁ a₂, ← h2, dist_comm]
  have hu : u ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨⟨ha1, ha2⟩, ⟨hc1, hc2⟩⟩ := bricard_quad_halfTurn_swap h1 h2' hne
  change dist (halfTurnPoint nA u b₂) a₁ = dist b₂ a₂ ∧
    dist (halfTurnPoint nA u b₂) a₂ = dist b₂ a₁ ∧
    dist (halfTurnPoint nA u b₂) c₁ = dist b₂ c₂ ∧
    dist (halfTurnPoint nA u b₂) c₂ = dist b₂ c₁
  exact ⟨(congrArg (dist _) ha2.symm).trans (dist_halfTurnPoint hu b₂ a₂),
    (congrArg (dist _) ha1.symm).trans (dist_halfTurnPoint hu b₂ a₁),
    (congrArg (dist _) hc2.symm).trans (dist_halfTurnPoint hu b₂ c₂),
    (congrArg (dist _) hc1.symm).trans (dist_halfTurnPoint hu b₂ c₁)⟩

/-- Vertex placement $(A_1, A_2, B_1, B_2, C_1, C_2)$ on `Fin 6` for a Bricard octahedron of type 1,
where $C_1$ is the $180^{\circ}$ image of $C_2$ around the midpoint line joining
$N_A = \frac{1}{2}(a_1 + a_2)$ and $N_B = \frac{1}{2}(b_1 + b_2)$. -/
noncomputable def bricardType1Pos (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![a₁, a₂, b₁, b₂,
    halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
      ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) c₂,
    c₂]

/-- Explicit matrix-tuple formula for `bricardType1Pos`. -/
theorem bricardType1Pos_def (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ =
      ![a₁, a₂, b₁, b₂,
        halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
          ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) c₂,
        c₂] :=
  rfl

@[simp, grind =] theorem bricardType1Pos_zero (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 0 = a₁ := rfl
@[simp, grind =] theorem bricardType1Pos_one (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 1 = a₂ := rfl
@[simp, grind =] theorem bricardType1Pos_two (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 2 = b₁ := rfl
@[simp, grind =] theorem bricardType1Pos_three (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 3 = b₂ := rfl
@[simp, grind =] theorem bricardType1Pos_four (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 4 =
      halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) c₂ := rfl
@[simp, grind =] theorem bricardType1Pos_five (a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)) :
    bricardType1Pos a₁ a₂ b₁ b₂ c₂ 5 = c₂ := rfl

/-- Opposite-edge length equalities of `bricardType1Pos`: all six pairs of opposite edges of the
octahedron have equal lengths when $|a_1 b_1| = |a_2 b_2|$, $|b_1 a_2| = |b_2 a_1|$, and
$N_A \ne N_B$. -/
theorem bricardType1Pos_opp_edges_eq {a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁)
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (b₁ + b₂)) :
    let p := bricardType1Pos a₁ a₂ b₁ b₂ c₂
    dist (p 0) (p 2) = dist (p 1) (p 3) ∧ dist (p 2) (p 1) = dist (p 3) (p 0) ∧
      dist (p 4) (p 0) = dist (p 5) (p 1) ∧ dist (p 4) (p 1) = dist (p 5) (p 0) ∧
      dist (p 4) (p 2) = dist (p 5) (p 3) ∧ dist (p 4) (p 3) = dist (p 5) (p 2) := by
  have h2_comm : dist a₁ b₂ = dist a₂ b₁ := by rw [dist_comm a₁ b₂, ← h2, dist_comm]
  obtain ⟨hca1, hca2, hcb1, hcb2⟩ := dist_bricardOppositeVertex (b₂ := c₂) h1 h2_comm hne
  exact ⟨h1, h2, hca1, hca2, hcb1, hcb2⟩

/-- Antipodal vertex involution on `Fin 6` exchanging opposite vertices of `octComplex`:
$0 \leftrightarrow 1$ ($A_1 \leftrightarrow A_2$), $2 \leftrightarrow 3$
($B_1 \leftrightarrow B_2$), and $4 \leftrightarrow 5$ ($C_1 \leftrightarrow C_2$). -/
def octBricardSymmIdx : Fin 6 ≃ Fin 6 where
  toFun i := match i.1 with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | _ => 0
  invFun i := match i.1 with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | _ => 0
  left_inv := fun i ↦ by revert i; decide
  right_inv := fun i ↦ by revert i; decide

/-- Explicit piecewise formula for `octBricardSymmIdx`. -/
theorem octBricardSymmIdx_def (i : Fin 6) :
    octBricardSymmIdx i = match i.1 with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | _ => 0 := rfl

@[simp, grind =] theorem octBricardSymmIdx_symm : octBricardSymmIdx.symm = octBricardSymmIdx := rfl
@[simp, grind =] theorem octBricardSymmIdx_apply_self (i : Fin 6) :
    octBricardSymmIdx (octBricardSymmIdx i) = i := octBricardSymmIdx.left_inv i

/-- The antipodal vertex involution `octBricardSymmIdx` preserves `octTriangles`. -/
theorem octTriangles_image_octBricardSymmIdx :
    octTriangles.image (Finset.image octBricardSymmIdx) = octTriangles := by
  rw [octTriangles_def]; decide

/-- The antipodal vertex involution `octBricardSymmIdx` preserves `octComplex`. -/
theorem map_octComplex_octBricardSymmIdx :
    octComplex.toPreAbstractSimplicialComplex.map octBricardSymmIdx =
      octComplex.toPreAbstractSimplicialComplex := by
  rw [octComplex_toPreAbstractSimplicialComplex, map_precomplexOfTriangles,
    octTriangles_image_octBricardSymmIdx]

/-- The $180^{\circ}$ rotation around $\lambda = N_A N_B$ intertwines `bricardType1Pos` with
`octBricardSymmIdx`. -/
theorem halfTurnPoint_bricardType1Pos {a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁)
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (b₁ + b₂)) (v : Fin 6) :
    halfTurnPoint ((1 / 2 : ℝ) • (a₁ + a₂))
      ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂))
      (bricardType1Pos a₁ a₂ b₁ b₂ c₂ v) =
      bricardType1Pos a₁ a₂ b₁ b₂ c₂ (octBricardSymmIdx v) := by
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := bricard_quad_halfTurn_swap h1 h2 hne
  have hu : (1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂) ≠ 0 := sub_ne_zero.mpr hne.symm
  fin_cases v
  · exact ha1
  · exact ha2
  · exact hb1
  · exact hb2
  · exact halfTurnPoint_apply_self hu c₂
  · rfl

/-- The realized polyhedral surface of a Bricard octahedron of type 1 is mapped onto itself by the
$180^{\circ}$ rotation around $\lambda = N_A N_B$. -/
theorem image_polyhedronSet_bricardType1Pos {a₁ a₂ b₁ b₂ c₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist a₁ b₁ = dist a₂ b₂) (h2 : dist b₁ a₂ = dist b₂ a₁)
    (hne : (1 / 2 : ℝ) • (a₁ + a₂) ≠ (1 / 2 : ℝ) • (b₁ + b₂)) :
    (halfTurnIsometry ((1 / 2 : ℝ) • (a₁ + a₂))
        ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂))
        (sub_ne_zero.mpr hne.symm)) ''
      polyhedronSet octComplex (bricardType1Pos a₁ a₂ b₁ b₂ c₂) =
      polyhedronSet octComplex (bricardType1Pos a₁ a₂ b₁ b₂ c₂) := by
  let g := halfTurnIsometry ((1 / 2 : ℝ) • (a₁ + a₂))
    ((1 / 2 : ℝ) • (b₁ + b₂) - (1 / 2 : ℝ) • (a₁ + a₂)) (sub_ne_zero.mpr hne.symm)
  let p := bricardType1Pos a₁ a₂ b₁ b₂ c₂
  have hcomp : (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ p =
      p ∘ octBricardSymmIdx := funext fun v ↦ halfTurnPoint_bricardType1Pos h1 h2 hne v
  rw [image_polyhedronSet_affineIsometryEquiv, hcomp]
  have hmap1 : octComplex.toPreAbstractSimplicialComplex.map octBricardSymmIdx ≤
      octComplex.toPreAbstractSimplicialComplex := map_octComplex_octBricardSymmIdx.le
  let fSimp : PreAbstractSimplicialComplex.SimplicialMap
      octComplex.toPreAbstractSimplicialComplex octComplex.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.SimplicialMap.ofMapLE octBricardSymmIdx hmap1
  have hreal (x : octComplex.Realization) :
      realizeMap octComplex p (fSimp.realizationMap x) =
        realizeMap octComplex (p ∘ octBricardSymmIdx) x := by
    simp only [realizeMap_def, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    rw [Finsupp.sum_mapDomain_index (fun v ↦ zero_smul ℝ (p v))
      (fun v c₁ c₂ ↦ add_smul c₁ c₂ (p v))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
    rfl
  have hinvol (x : octComplex.Realization) :
      fSimp.realizationMap (fSimp.realizationMap x) = x := by
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE, ← Finsupp.mapDomain_comp]
    have hid : (octBricardSymmIdx : Fin 6 → Fin 6) ∘ (octBricardSymmIdx : Fin 6 → Fin 6) = id :=
      funext octBricardSymmIdx_apply_self
    rw [hid, Finsupp.mapDomain_id]
  ext y
  simp only [mem_polyhedronSet_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fSimp.realizationMap x, (hreal x).trans hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨fSimp.realizationMap x, by rw [← hreal, hinvol, hx]⟩⟩

private def fin4NeZeroEquiv' : {i : Fin 4 // i ≠ 0} ≃ Fin 3 where
  toFun x := ⟨x.1.val - 1, by omega⟩
  invFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  left_inv x := by ext; have hx : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h); simp; omega
  right_inv j := by ext; simp

private lemma span_eq_top_of_linearIndependent_three
    {v : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hv : LinearIndependent ℝ v) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hv, Fintype.card_fin, finrank_euclideanSpace_fin]

/-- Any point in $\mathbb{R}^3$ is uniquely determined by its Euclidean distances to an affinely
independent $4$-tuple $q : \mathrm{Fin}\,4 \to \mathbb{R}^3$. -/
theorem eq_of_forall_dist_eq_of_affineIndependent {q : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {x y : EuclideanSpace ℝ (Fin 3)} (haff : AffineIndependent ℝ q)
    (hd : ∀ i : Fin 4, dist x (q i) = dist y (q i)) : x = y := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ q j.succ - q 0
  have hli_sub : LinearIndependent ℝ (fun i : {i : Fin 4 // i ≠ 0} ↦ q i.1 -ᵥ q 0) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ q 0).mp haff
  have hv_li : LinearIndependent ℝ v := by
    refine (linearIndependent_equiv' fin4NeZeroEquiv' ?_).mp hli_sub
    ext ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  have horth : ∀ j : Fin 3, ⟪x - y, v j⟫_ℝ = 0 := by
    intro j
    have h0 : ‖x - q 0‖ ^ 2 = ‖y - q 0‖ ^ 2 := by simp only [← dist_eq_norm, hd 0]
    have hj : ‖x - q j.succ‖ ^ 2 = ‖y - q j.succ‖ ^ 2 := by simp only [← dist_eq_norm, hd j.succ]
    have ex : x - q j.succ = (x - q 0) - v j := by dsimp [v]; abel
    have ey : y - q j.succ = (y - q 0) - v j := by dsimp [v]; abel
    rw [ex, ey, norm_sub_sq_real (x - q 0) (v j), norm_sub_sq_real (y - q 0) (v j), h0] at hj
    have hdiff : ⟪x - q 0, v j⟫_ℝ = ⟪y - q 0, v j⟫_ℝ := by linarith
    calc ⟪x - y, v j⟫_ℝ = ⟪(x - q 0) - (y - q 0), v j⟫_ℝ := by congr 1; abel
      _ = 0 := by rw [inner_sub_left, hdiff, sub_self]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := span_eq_top_of_linearIndependent_three hv_li
  have hmem_orth : ∀ w ∈ Submodule.span ℝ (Set.range v), ⟪x - y, w⟫_ℝ = 0 := fun w hw ↦
    Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact horth j) (inner_zero_right _)
      (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
      (fun r w₁ _ h₁ ↦ by rw [inner_smul_right, h₁, mul_zero]) hw
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hmem_orth (x - y) (hspan ▸ Submodule.mem_top)))

/-- **Four-Point Euclidean Distance Uniqueness**: if $(q_0, q_1, q_2, q_3)$ are affinely
independent in $\mathbb{R}^3$ and $x, y \in \mathbb{R}^3$ lie at equal distances from each $q_i$,
then $x = y$. -/
theorem eq_of_dist_eq_four_affineIndependent {q₀ q₁ q₂ q₃ x y : EuclideanSpace ℝ (Fin 3)}
    (haff : AffineIndependent ℝ ![q₀, q₁, q₂, q₃])
    (h0 : dist x q₀ = dist y q₀) (h1 : dist x q₁ = dist y q₁)
    (h2 : dist x q₂ = dist y q₂) (h3 : dist x q₃ = dist y q₃) : x = y := by
  refine eq_of_forall_dist_eq_of_affineIndependent haff fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end BricardType1

/-! ### 3. Two-Tetrahedra Rigidity Propagation, Diagonal Classification, and Lemma 1 -/

section Lemma1

private def fin3NeZeroEquiv' : {i : Fin 3 // i ≠ 0} ≃ Fin 2 where
  toFun x := ⟨x.1.val - 1, by omega⟩
  invFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  left_inv x := by ext; have hx : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h); simp; omega
  right_inv j := by ext; simp

private lemma linearIsometry_fixing_plane_dichotomy
    {u₁ u₂ n : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![u₁, u₂])
    (hn1 : ‖n‖ = 1) (hu1n : ⟪u₁, n⟫_ℝ = 0) (hu2n : ⟪u₂, n⟫_ℝ = 0)
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hLu1 : L u₁ = u₁) (hLu2 : L u₂ = u₂) :
    (∀ v, L v = v) ∨ (∀ v, L v = v - (2 * ⟪v, n⟫_ℝ) • n) := by
  have hli3 : LinearIndependent ℝ ![u₁, u₂, n] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hin : ⟪g 0 • u₁ + g 1 • u₂ + g 2 • n, n⟫_ℝ = 0 := by rw [hg, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu1n, hu2n, real_inner_self_eq_norm_sq, hn1] at hin
    have hg2 : g 2 = 0 := by linarith
    rw [hg2, zero_smul, add_zero] at hg
    obtain ⟨hg0, hg1⟩ := LinearIndependent.pair_iff.mp hli (g 0) (g 1) hg
    intro i; fin_cases i <;> assumption
  have hspan3 : Submodule.span ℝ (Set.range ![u₁, u₂, n]) = ⊤ :=
    span_eq_top_of_linearIndependent_three hli3
  have hLn_u1 : ⟪u₁, L n⟫_ℝ = 0 := by rw [← hLu1, L.inner_map_map, hu1n]
  have hLn_u2 : ⟪u₂, L n⟫_ℝ = 0 := by rw [← hLu2, L.inner_map_map, hu2n]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show L n ∈ Submodule.span ℝ (Set.range ![u₁, u₂, n]) from hspan3 ▸ Submodule.mem_top)
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hLn_eq : L n = c 2 • n := sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    have heq : L n - c 2 • n = c 0 • u₁ + c 1 • u₂ := by rw [← hc]; abel
    nth_rw 1 [heq]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
      inner_sub_right, inner_smul_right, inner_smul_right, hLn_u1, hLn_u2, hu1n, hu2n]; ring
  have hc2_abs : |c 2| = 1 := by
    have hnorm := L.norm_map n; rwa [hLn_eq, norm_smul, Real.norm_eq_abs, hn1, mul_one] at hnorm
  have eq_of_agree : ∀ (R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      R u₁ = L u₁ → R u₂ = L u₂ → R n = L n → ∀ v, L v = R v := fun R h1 h2 h3 v ↦
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact h1.symm; exact h2.symm;
        exact h3.symm])
      (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, map_smul, hx])
      (show v ∈ Submodule.span ℝ (Set.range ![u₁, u₂, n]) from hspan3 ▸ Submodule.mem_top)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc2_abs with hc2 | hc2
  · left; rw [hc2, one_smul] at hLn_eq
    exact eq_of_agree LinearMap.id hLu1.symm hLu2.symm hLn_eq.symm
  · right; rw [hc2] at hLn_eq
    have hR_eq : ∀ v, (-halfTurnLinearMap n) v = v - (2 * ⟪v, n⟫_ℝ) • n := fun v ↦ by
      simp [halfTurnLinearMap_apply, hn1]
    have hRn : (-halfTurnLinearMap n) n = L n := by
      rw [hR_eq, real_inner_self_eq_norm_sq, hn1, hLn_eq]; module
    intro v; rw [eq_of_agree (-halfTurnLinearMap n) (by simp [hR_eq, hu1n, hLu1])
      (by simp [hR_eq, hu2n, hLu2]) hRn v, hR_eq]

private lemma dist_eq_or_reflect_of_dist_to_triangle_eq
    {a₀ b₀ c₀ x₀ y₀ a' b' c' x' y' n : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![b₀ - a₀, c₀ - a₀])
    (hn1 : ‖n‖ = 1) (hu1n : ⟪b₀ - a₀, n⟫_ℝ = 0) (hu2n : ⟪c₀ - a₀, n⟫_ℝ = 0)
    (hab : dist a' b' = dist a₀ b₀) (hac : dist a' c' = dist a₀ c₀)
    (hbc : dist b' c' = dist b₀ c₀)
    (hxa : dist x' a' = dist x₀ a₀) (hxb : dist x' b' = dist x₀ b₀)
    (hxc : dist x' c' = dist x₀ c₀)
    (hya : dist y' a' = dist y₀ a₀) (hyb : dist y' b' = dist y₀ b₀)
    (hyc : dist y' c' = dist y₀ c₀) :
    dist x' y' = dist x₀ y₀ ∨
      dist x' y' = dist x₀ (y₀ - (2 * ⟪y₀ - a₀, n⟫_ℝ) • n) := by
  have hax : dist a' x' = dist a₀ x₀ := by rw [dist_comm, hxa, dist_comm]
  have hbx : dist b' x' = dist b₀ x₀ := by rw [dist_comm, hxb, dist_comm]
  have hcx : dist c' x' = dist c₀ x₀ := by rw [dist_comm, hxc, dist_comm]
  have hay : dist a' y' = dist a₀ y₀ := by rw [dist_comm, hya, dist_comm]
  have hby : dist b' y' = dist b₀ y₀ := by rw [dist_comm, hyb, dist_comm]
  have hcy : dist c' y' = dist c₀ y₀ := by rw [dist_comm, hyc, dist_comm]
  have hba : dist b' a' = dist b₀ a₀ := by rw [dist_comm, hab, dist_comm]
  have hca : dist c' a' = dist c₀ a₀ := by rw [dist_comm, hac, dist_comm]
  have hcb : dist c' b' = dist c₀ b₀ := by rw [dist_comm, hbc, dist_comm]
  have hx_cong : AreCongruentRealizations ![a₀, b₀, c₀, x₀] ![a', b', c', x'] := by
    rw [areCongruentRealizations_iff_forall_dist_eq]
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hab, hac, hbc, hba, hca, hcb, hxa, hxb, hxc, hax, hbx, hcx]
  have hy_cong : AreCongruentRealizations ![a₀, b₀, c₀, y₀] ![a', b', c', y'] := by
    rw [areCongruentRealizations_iff_forall_dist_eq]
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hab, hac, hbc, hba, hca, hcb, hya, hyb, hyc, hay, hby, hcy]
  obtain ⟨gx, hgx⟩ := areCongruentRealizations_iff.mp hx_cong
  obtain ⟨gy, hgy⟩ := areCongruentRealizations_iff.mp hy_cong
  let φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (gy.trans gx.symm).toRealAffineIsometryEquiv
  have hφ_apply : ∀ z, φ z = gx.symm (gy z) := fun z ↦ by simp [φ]
  have hφa : φ a₀ = a₀ := by
    rw [hφ_apply, show gy a₀ = a' from hgy 0, ← show gx a₀ = a' from hgx 0, gx.symm_apply_apply]
  have hφb : φ b₀ = b₀ := by
    rw [hφ_apply, show gy b₀ = b' from hgy 1, ← show gx b₀ = b' from hgx 1, gx.symm_apply_apply]
  have hφc : φ c₀ = c₀ := by
    rw [hφ_apply, show gy c₀ = c' from hgy 2, ← show gx c₀ = c' from hgx 2, gx.symm_apply_apply]
  have hdist_xy : dist x' y' = dist x₀ (φ y₀) := by
    rw [← show gx x₀ = x' from hgx 3, ← show gy y₀ = y' from hgy 3,
      ← gx.symm.dist_eq (gx x₀) (gy y₀), gx.symm_apply_apply, hφ_apply]
  let L := φ.linearIsometryEquiv
  have hmap_sub : ∀ p q, L (p - q) = φ p - φ q := fun p q ↦ by
    simpa only [L, vsub_eq_sub] using φ.map_vsub p q
  have hLu1 : L (b₀ - a₀) = b₀ - a₀ := by rw [hmap_sub, hφb, hφa]
  have hLu2 : L (c₀ - a₀) = c₀ - a₀ := by rw [hmap_sub, hφc, hφa]
  have hφy : φ y₀ = L (y₀ - a₀) + a₀ := by rw [hmap_sub, hφa, sub_add_cancel]
  rcases linearIsometry_fixing_plane_dichotomy hli hn1 hu1n hu2n L hLu1 hLu2 with hId | hRefl
  · left; rw [hdist_xy, hφy, hId (y₀ - a₀), sub_add_cancel]
  · right; rw [hdist_xy, hφy, hRefl (y₀ - a₀)]; congr 1; abel

/-- **Two-Tetrahedra Rigidity Propagation**: if five continuous trajectories
$a, b, c, x, y : \mathbb{R} \to \mathbb{R}^3$ on $[\alpha, \beta)$ preserve all nine pairwise
distances among $\{a, b, c\}$ and between $\{x, y\}$ and $\{a, b, c\}$, and $(a(\alpha), b(\alpha),
c(\alpha))$ are affinely independent, then the apex-to-apex distance $\mathrm{dist}(x(t), y(t))$ is
also constant on $[\alpha, \beta)$. -/
theorem dist_const_of_dist_to_affIndep_triangle_const {α β : ℝ}
    {a b c x y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ContinuousOn x (Set.Ico α β)) (hy : ContinuousOn y (Set.Ico α β))
    (haff : AffineIndependent ℝ ![a α, b α, c α])
    (hab : ∀ t ∈ Set.Ico α β, dist (a t) (b t) = dist (a α) (b α))
    (hac : ∀ t ∈ Set.Ico α β, dist (a t) (c t) = dist (a α) (c α))
    (hbc : ∀ t ∈ Set.Ico α β, dist (b t) (c t) = dist (b α) (c α))
    (hxa : ∀ t ∈ Set.Ico α β, dist (x t) (a t) = dist (x α) (a α))
    (hxb : ∀ t ∈ Set.Ico α β, dist (x t) (b t) = dist (x α) (b α))
    (hxc : ∀ t ∈ Set.Ico α β, dist (x t) (c t) = dist (x α) (c α))
    (hya : ∀ t ∈ Set.Ico α β, dist (y t) (a t) = dist (y α) (a α))
    (hyb : ∀ t ∈ Set.Ico α β, dist (y t) (b t) = dist (y α) (b α))
    (hyc : ∀ t ∈ Set.Ico α β, dist (y t) (c t) = dist (y α) (c α)) :
    ∀ t ∈ Set.Ico α β, dist (x t) (y t) = dist (x α) (y α) := by
  have hli_sub : LinearIndependent ℝ
      (fun i : {i : Fin 3 // i ≠ 0} ↦ ![a α, b α, c α] i.1 -ᵥ ![a α, b α, c α] 0) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ ![a α, b α, c α] 0).mp haff
  have hli : LinearIndependent ℝ ![b α - a α, c α - a α] := by
    refine (linearIndependent_equiv' fin3NeZeroEquiv' ?_).mp hli_sub
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
  obtain ⟨n, hn1, hu1n, hu2n⟩ := exists_unit_orth_two (b α - a α) (c α - a α)
  let d₁ : ℝ := dist (x α) (y α)
  let d₂ : ℝ := dist (x α) (y α - (2 * ⟪y α - a α, n⟫_ℝ) • n)
  let f : ℝ → ℝ := fun s ↦ dist (x s) (y s)
  have hf_cont : ContinuousOn f (Set.Ico α β) :=
    continuous_dist.comp_continuousOn (hx.prodMk hy)
  have hf_two : ∀ s ∈ Set.Ico α β, f s = d₁ ∨ f s = d₂ := fun s hs ↦
    dist_eq_or_reflect_of_dist_to_triangle_eq hli hn1 hu1n hu2n
      (hab s hs) (hac s hs) (hbc s hs) (hxa s hs) (hxb s hs) (hxc s hs)
      (hya s hs) (hyb s hs) (hyc s hs)
  intro t ht
  rcases hf_two t ht with h1 | h2
  · exact h1
  · by_contra hne
    have hd_ne : d₁ ≠ d₂ := fun heq ↦ hne (h2.trans heq.symm)
    have hsub : Set.Icc α t ⊆ Set.Ico α β := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hf_icc : ContinuousOn f (Set.Icc α t) := hf_cont.mono hsub
    have hfα : f α = d₁ := rfl
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · have hmid : (d₁ + d₂) / 2 ∈ Set.Icc (f α) (f t) := by
        rw [hfα, h2]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hf_icc hmid
      rcases hf_two s (hsub hs) with hs1 | hs2 <;> linarith
    · have hmid : (d₁ + d₂) / 2 ∈ Set.Icc (f t) (f α) := by
        rw [hfα, h2]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1 hf_icc hmid
      rcases hf_two s (hsub hs) with hs1 | hs2 <;> linarith

private lemma mem_octComplex_iff {σ : Finset (Fin 6)} :
    σ ∈ octComplex ↔ σ.Nonempty ∧ ∃ t ∈ octTriangles, σ ⊆ t := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    octComplex_toPreAbstractSimplicialComplex, mem_precomplexOfTriangles_iff]

private lemma mem_octComplex_card_three_iff {σ : Finset (Fin 6)} :
    (σ ∈ octComplex ∧ σ.card = 3) ↔ σ ∈ octTriangles := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    octComplex_toPreAbstractSimplicialComplex]
  exact mem_precomplexOfTriangles_card_three_iff (fun _ ht ↦ card_eq_three_of_mem_octTriangles ht)

private lemma mem_octComplex_of_mem_octTriangles {t : Finset (Fin 6)} (ht : t ∈ octTriangles) :
    t ∈ octComplex := (mem_octComplex_card_three_iff.mpr ht).1

private lemma edges_mem_of_mem_octTriangles {a b c : Fin 6}
    (ht : ({a, b, c} : Finset (Fin 6)) ∈ octTriangles) :
    ({a, b} : Finset (Fin 6)) ∈ octComplex ∧ ({a, c} : Finset (Fin 6)) ∈ octComplex ∧
      ({b, c} : Finset (Fin 6)) ∈ octComplex ∧ ({b, a} : Finset (Fin 6)) ∈ octComplex := by
  have sub : ∀ x y : Fin 6, ({x, y} : Finset (Fin 6)) ⊆ {a, b, c} →
      ({x, y} : Finset (Fin 6)) ∈ octComplex :=
    fun x y h ↦ mem_octComplex_iff.mpr ⟨⟨x, Finset.mem_insert_self _ _⟩, _, ht, h⟩
  exact ⟨sub a b (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    sub a c (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    sub b c (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    sub b a (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩

/-- Classification of the diagonals of `octComplex`: two vertices $u, v \in \mathrm{Fin}\,6$ form a
diagonal of the octahedron if and only if $\{u, v\}$ is one of the three antipodal pairs
$\{0, 1\}$, $\{2, 3\}$, or $\{4, 5\}$. -/
theorem isDiagonal_octComplex_iff {u v : Fin 6} :
    IsDiagonal octComplex u v ↔
      ({u, v} : Finset (Fin 6)) = {0, 1} ∨ ({u, v} : Finset (Fin 6)) = {2, 3} ∨
        ({u, v} : Finset (Fin 6)) = {4, 5} := by
  rw [isDiagonal_iff, mem_octComplex_iff, octTriangles_def]; fin_cases u <;> fin_cases v <;> decide

/-- Every diagonal of `octComplex` is a small diagonal. -/
theorem isSmallDiagonal_octComplex_iff {u v : Fin 6} :
    IsSmallDiagonal octComplex u v ↔ IsDiagonal octComplex u v := by
  rw [isSmallDiagonal_iff]; refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have htri : ∀ τ : Finset (Fin 6), (∃ t ∈ octTriangles, τ = t) → τ ∈ octComplex :=
    fun _ ⟨t, ht, heq⟩ ↦ heq ▸ mem_octComplex_of_mem_octTriangles ht
  have hpair : ∀ {x y : Fin 6} (a b : Fin 6), a ≠ b → ({u, v} : Finset (Fin 6)) = {x, y} →
      ({a, b, x} : Finset (Fin 6)) ∈ octComplex → ({a, b, y} : Finset (Fin 6)) ∈ octComplex →
      ∃ a' b' : Fin 6, a' ≠ b' ∧ ({a', b', u} : Finset (Fin 6)) ∈ octComplex ∧
        ({a', b', v} : Finset (Fin 6)) ∈ octComplex := by
    intro x y a b hab heq hx hy
    have hu_mem : u ∈ ({x, y} : Finset (Fin 6)) := by rw [← heq]; simp
    have hv_mem : v ∈ ({x, y} : Finset (Fin 6)) := by rw [← heq]; simp
    have huv : u ≠ v := (isDiagonal_iff.mp h).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨a, b, hab, hx, hy⟩
    · exact ⟨a, b, hab, hy, hx⟩
    · exact absurd rfl huv
  rcases isDiagonal_octComplex_iff.mp h with h01 | h23 | h45
  · exact hpair 2 4 (by decide) h01 (htri _ (by rw [octTriangles_def]; decide))
      (htri _ (by rw [octTriangles_def]; decide))
  · exact hpair 0 4 (by decide) h23 (htri _ (by rw [octTriangles_def]; decide))
      (htri _ (by rw [octTriangles_def]; decide))
  · exact hpair 0 2 (by decide) h45 (htri _ (by rw [octTriangles_def]; decide))
      (htri _ (by rw [octTriangles_def]; decide))

private lemma affineIndependent_octEdge_four {p₀ : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hfaces : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ octTriangles →
      a ≠ b → a ≠ c → b ≠ c → AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c])
    (hdihed : ∀ e ∈ octEdges,
      edgeDihedralAngle octComplex p₀ e ≠ 0 ∧ edgeDihedralAngle octComplex p₀ e ≠ Real.pi)
    {a b c d : Fin 6} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset (Fin 6))) (hd : d ∉ ({a, b} : Finset (Fin 6)))
    (hab_edge : ({a, b} : Finset (Fin 6)) ∈ octEdges)
    (htc : ({a, b, c} : Finset (Fin 6)) ∈ octTriangles)
    (htd : ({a, b, d} : Finset (Fin 6)) ∈ octTriangles)
    (huniq : ∀ t ∈ octTriangles, ({a, b} : Finset (Fin 6)) ⊆ t →
      t = {a, b, c} ∨ t = {a, b, d}) :
    AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c, p₀ d] := by
  have haff_c := hfaces a b c htc hab (fun h ↦ hc (by simp [h])) (fun h ↦ hc (by simp [h]))
  have haff_d := hfaces a b d htd hab (fun h ↦ hd (by simp [h])) (fun h ↦ hd (by simp [h]))
  have heq_ang : edgeDihedralAngle octComplex p₀ {a, b} =
      dihedralAngle (p₀ a) (p₀ b) (p₀ c) (p₀ d) :=
    edgeDihedralAngle_eq octComplex p₀ hab hcd hc hd
      (mem_octComplex_of_mem_octTriangles htc) (mem_octComplex_of_mem_octTriangles htd)
      (fun t ht hcard hsub ↦ huniq t (mem_octComplex_card_three_iff.mp ⟨ht, hcard⟩) hsub)
  have hne := hdihed {a, b} hab_edge; rw [heq_ang] at hne
  exact (dihedralAngle_ne_zero_and_ne_pi_iff_affineIndependent haff_c haff_d).mp hne

private lemma affineIndependent_subtriple_023 {p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![p₀, p₁, p₂, p₃]) : AffineIndependent ℝ ![p₀, p₂, p₃] := by
  let emb : Fin 3 ↪ Fin 4 :=
    { toFun := ![0, 2, 3], inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hcomp : (![p₀, p₁, p₂, p₃] ∘ emb) = ![p₀, p₂, p₃] := by ext i x; fin_cases i <;> rfl
  rw [← hcomp]; exact h.comp_embedding emb

private lemma oct_diag_propagate {p₀ : Fin 6 → EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    {P : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 3)} (hPα : P α = p₀)
    (hcont : ∀ v : Fin 6, ContinuousOn (fun t ↦ P t v) (Set.Ico α β))
    (hdist : ∀ t ∈ Set.Ico α β, ∀ u v : Fin 6, ({u, v} : Finset (Fin 6)) ∈ octComplex →
      dist (P t u) (P t v) = dist (p₀ u) (p₀ v))
    (hfaces : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ octTriangles →
      a ≠ b → a ≠ c → b ≠ c → AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c])
    (hdihed : ∀ e ∈ octEdges,
      edgeDihedralAngle octComplex p₀ e ≠ 0 ∧ edgeDihedralAngle octComplex p₀ e ≠ Real.pi)
    {a b c d b' : Fin 6} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset (Fin 6))) (hd : d ∉ ({a, b} : Finset (Fin 6)))
    (hab_edge : ({a, b} : Finset (Fin 6)) ∈ octEdges)
    (htc : ({a, b, c} : Finset (Fin 6)) ∈ octTriangles)
    (htd : ({a, b, d} : Finset (Fin 6)) ∈ octTriangles)
    (huniq : ∀ t ∈ octTriangles, ({a, b} : Finset (Fin 6)) ⊆ t → t = {a, b, c} ∨ t = {a, b, d})
    (hb'a : ({b', a} : Finset (Fin 6)) ∈ octComplex)
    (hb'c : ({b', c} : Finset (Fin 6)) ∈ octComplex)
    (hb'd : ({b', d} : Finset (Fin 6)) ∈ octComplex)
    (hcd_const : ∀ t ∈ Set.Ico α β, dist (P t c) (P t d) = dist (p₀ c) (p₀ d)) :
    ∀ t ∈ Set.Ico α β, dist (P t b) (P t b') = dist (p₀ b) (p₀ b') := by
  have haff3 : AffineIndependent ℝ ![P α a, P α c, P α d] := by
    rw [hPα]; exact affineIndependent_subtriple_023
      (affineIndependent_octEdge_four hfaces hdihed hab hcd hc hd hab_edge htc htd huniq)
  obtain ⟨_, hac_mem, hbc_mem, hba_mem⟩ := edges_mem_of_mem_octTriangles htc
  obtain ⟨_, had_mem, hbd_mem, _⟩ := edges_mem_of_mem_octTriangles htd
  have hres := dist_const_of_dist_to_affIndep_triangle_const
    (a := fun t ↦ P t a) (b := fun t ↦ P t c) (c := fun t ↦ P t d)
    (x := fun t ↦ P t b) (y := fun t ↦ P t b') (hcont b) (hcont b') haff3
    (fun t ht ↦ by rw [hPα]; exact hdist t ht a c hac_mem)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht a d had_mem)
    (fun t ht ↦ by rw [hPα]; exact hcd_const t ht)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b a hba_mem)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b c hbc_mem)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b d hbd_mem)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b' a hb'a)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b' c hb'c)
    (fun t ht ↦ by rw [hPα]; exact hdist t ht b' d hb'd)
  intro t ht; simpa [hPα] using hres t ht

private lemma pair_dist_eq_of_finset_eq {q₁ q₂ : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    {x y a b : Fin 6} (hxy : x ≠ y) (heq : ({x, y} : Finset (Fin 6)) = {a, b})
    (hd : dist (q₁ a) (q₁ b) = dist (q₂ a) (q₂ b)) :
    dist (q₁ x) (q₁ y) = dist (q₂ x) (q₂ y) := by
  have hx : x ∈ ({a, b} : Finset (Fin 6)) := by rw [← heq]; simp
  have hy : y ∈ ({a, b} : Finset (Fin 6)) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hd
  · rw [dist_comm (q₁ x), dist_comm (q₂ x)]; exact hd
  · exact absurd rfl hxy

/-- Bricard diagonal non-constancy: during any parameterized flex of an octahedron whose
triangular faces are nondegenerate and whose initial dihedral angles avoid $0$ and $\pi$, no
diagonal has constant length on $[\alpha, \beta)$. -/
theorem bricard_all_diagonals_change
    {p₀ : Fin 6 → EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    {P : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hflex : IsParameterizedFlex octComplex p₀ α β P)
    (hfaces : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ octTriangles →
      a ≠ b → a ≠ c → b ≠ c → AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c])
    (hdihed : ∀ e ∈ octEdges,
      edgeDihedralAngle octComplex p₀ e ≠ 0 ∧ edgeDihedralAngle octComplex p₀ e ≠ Real.pi) :
    ∀ u v : Fin 6, IsDiagonal octComplex u v →
      ¬ ∃ d : ℝ, ∀ t ∈ Set.Ico α β, dist (P t u) (P t v) = d := by
  obtain ⟨hαβ, hPα, hcont, hdist, hnot⟩ := isParameterizedFlex_iff.mp hflex
  have oct_step (a b c d b' : Fin 6)
      (hchk : a ≠ b ∧ c ≠ d ∧ c ∉ ({a, b} : Finset (Fin 6)) ∧ d ∉ ({a, b} : Finset (Fin 6)) ∧
        (({a, b} : Finset (Fin 6)).card = 2 ∧
          ∃ t ∈ octTriangles, ({a, b} : Finset (Fin 6)) ⊆ t) ∧
        ({a, b, c} : Finset (Fin 6)) ∈ octTriangles ∧
        ({a, b, d} : Finset (Fin 6)) ∈ octTriangles ∧
        (∀ t ∈ octTriangles, ({a, b} : Finset (Fin 6)) ⊆ t →
          t = {a, b, c} ∨ t = {a, b, d}) ∧
        (({b', a} : Finset (Fin 6)).Nonempty ∧
          ∃ t ∈ octTriangles, ({b', a} : Finset (Fin 6)) ⊆ t) ∧
        (({b', c} : Finset (Fin 6)).Nonempty ∧
          ∃ t ∈ octTriangles, ({b', c} : Finset (Fin 6)) ⊆ t) ∧
        (({b', d} : Finset (Fin 6)).Nonempty ∧
          ∃ t ∈ octTriangles, ({b', d} : Finset (Fin 6)) ⊆ t)) :
      (∀ t ∈ Set.Ico α β, dist (P t c) (P t d) = dist (p₀ c) (p₀ d)) →
      (∀ t ∈ Set.Ico α β, dist (P t b) (P t b') = dist (p₀ b) (p₀ b')) := by
    rcases hchk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact oct_diag_propagate hPα hcont hdist hfaces hdihed h1 h2 h3 h4
      (octEdges_def ▸ mem_edgesOfTriangles_iff.mpr h5) h6 h7 h8
      (mem_octComplex_iff.mpr h9) (mem_octComplex_iff.mpr h10) (mem_octComplex_iff.mpr h11)
  have prop_45_to_23 := oct_step 0 2 4 5 3 (by rw [octTriangles_def]; decide)
  have prop_23_to_01 := oct_step 4 0 2 3 1 (by rw [octTriangles_def]; decide)
  have prop_01_to_45 := oct_step 2 4 0 1 5 (by rw [octTriangles_def]; decide)
  intro u v hdiag ⟨d, hd⟩
  have hd_eq : d = dist (p₀ u) (p₀ v) := by
    have h0 := hd α (Set.left_mem_Ico.mpr hαβ); rwa [hPα, eq_comm] at h0
  have huv_const : ∀ t ∈ Set.Ico α β, dist (P t u) (P t v) = dist (p₀ u) (p₀ v) :=
    fun t ht ↦ (hd t ht).trans hd_eq
  have pair_const : ∀ {a b : Fin 6}, ({u, v} : Finset (Fin 6)) = {a, b} → a ≠ b →
      ∀ t ∈ Set.Ico α β, dist (P t a) (P t b) = dist (p₀ a) (p₀ b) :=
    fun heq hab t ht ↦ pair_dist_eq_of_finset_eq hab heq.symm (huv_const t ht)
  have hall_diag :
      (∀ t ∈ Set.Ico α β, dist (P t 0) (P t 1) = dist (p₀ 0) (p₀ 1)) ∧
      (∀ t ∈ Set.Ico α β, dist (P t 2) (P t 3) = dist (p₀ 2) (p₀ 3)) ∧
      (∀ t ∈ Set.Ico α β, dist (P t 4) (P t 5) = dist (p₀ 4) (p₀ 5)) := by
    rcases isDiagonal_octComplex_iff.mp hdiag with h01 | h23 | h45
    · have c01 := pair_const h01 (by decide)
      have c45 := prop_01_to_45 c01; exact ⟨c01, prop_45_to_23 c45, c45⟩
    · have c23 := pair_const h23 (by decide)
      have c01 := prop_23_to_01 c23; exact ⟨c01, c23, prop_01_to_45 c01⟩
    · have c45 := pair_const h45 (by decide)
      have c23 := prop_45_to_23 c45; exact ⟨prop_23_to_01 c23, c23, c45⟩
  let t_mid : ℝ := (α + β) / 2
  have ht_ioo : t_mid ∈ Set.Ioo α β := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
  have ht_ico : t_mid ∈ Set.Ico α β := ⟨ht_ioo.1.le, ht_ioo.2⟩
  apply hnot t_mid ht_ioo
  rw [areCongruentRealizations_iff_forall_dist_eq]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · by_cases hmem : ({i, j} : Finset (Fin 6)) ∈ octComplex
    · exact hdist t_mid ht_ico i j hmem
    · rcases isDiagonal_octComplex_iff.mp (isDiagonal_iff.mpr ⟨hij, hmem⟩) with h01 | h23 | h45
      · exact pair_dist_eq_of_finset_eq hij h01 (hall_diag.1 t_mid ht_ico)
      · exact pair_dist_eq_of_finset_eq hij h23 (hall_diag.2.1 t_mid ht_ico)
      · exact pair_dist_eq_of_finset_eq hij h45 (hall_diag.2.2 t_mid ht_ico)

private def octPart (v : Fin 6) : Fin 3 :=
  match v.1 with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2

private lemma octPart_inj_on_octTriangle :
    ∀ t ∈ octTriangles, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → octPart x ≠ octPart y := by
  rw [octTriangles_def]; decide

private lemma isDiagonal_of_octPart_eq {c d : Fin 6} (hcd : c ≠ d) (hp : octPart c = octPart d) :
    IsDiagonal octComplex c d := by
  rw [isDiagonal_octComplex_iff]; revert c d hcd hp; decide

private lemma isDiagonal_of_two_octTriangles {a b c d : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset (Fin 6))) (hd : d ∉ ({a, b} : Finset (Fin 6)))
    (htc : ({a, b, c} : Finset (Fin 6)) ∈ octTriangles)
    (htd : ({a, b, d} : Finset (Fin 6)) ∈ octTriangles) :
    IsDiagonal octComplex c d := by
  have hpab := octPart_inj_on_octTriangle _ htc a (by simp) b (by simp) hab
  have hpac := octPart_inj_on_octTriangle _ htc c (by simp) a (by simp) (fun h ↦ hc (by simp [h]))
  have hpbc := octPart_inj_on_octTriangle _ htc c (by simp) b (by simp) (fun h ↦ hc (by simp [h]))
  have hpad := octPart_inj_on_octTriangle _ htd d (by simp) a (by simp) (fun h ↦ hd (by simp [h]))
  have hpbd := octPart_inj_on_octTriangle _ htd d (by simp) b (by simp) (fun h ↦ hd (by simp [h]))
  have fin3_eq : ∀ p q r s : Fin 3, p ≠ q → r ≠ p → r ≠ q → s ≠ p → s ≠ q → r = s := by decide
  exact isDiagonal_of_octPart_eq hcd
    (fin3_eq (octPart a) (octPart b) (octPart c) (octPart d) hpab hpac hpbc hpad hpbd)

/-- Dihedral-angle non-constancy for Bricard octahedra: if a flexible octahedron in $\mathbb{R}^3$
has nondegenerate triangular faces and none of its initial dihedral angles equals $0$ or $\pi$, then
none of its twelve dihedral angles remains constant during the flex. -/
theorem lemma1_bricard_all_dihedral_angles_change
    {p₀ : Fin 6 → EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    {P : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hflex : IsParameterizedFlex octComplex p₀ α β P)
    (hfaces : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ octTriangles →
      a ≠ b → a ≠ c → b ≠ c → AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c])
    (hdihed : ∀ e ∈ octEdges,
      edgeDihedralAngle octComplex p₀ e ≠ 0 ∧ edgeDihedralAngle octComplex p₀ e ≠ Real.pi) :
    ∀ e ∈ octEdges, ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico α β, edgeDihedralAngle octComplex (P t) e = θ := by
  obtain ⟨hαβ, hPα, _, hdist, _⟩ := isParameterizedFlex_iff.mp hflex
  intro e he ⟨θ, hθ⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (card_eq_two_of_mem_octEdges he)
  obtain ⟨c, d, hcd, hc, hd, htc_ins, htd_ins, huniq_ins⟩ :=
    exists_two_triangles_of_mem_octEdges he
  have hins_eq : ∀ x : Fin 6, insert x ({a, b} : Finset (Fin 6)) = {a, b, x} := fun x ↦ by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have htc : ({a, b, c} : Finset (Fin 6)) ∈ octTriangles := hins_eq c ▸ htc_ins
  have htd : ({a, b, d} : Finset (Fin 6)) ∈ octTriangles := hins_eq d ▸ htd_ins
  have huniq : ∀ t ∈ octComplex, t.card = 3 → ({a, b} : Finset (Fin 6)) ⊆ t →
      t = {a, b, c} ∨ t = {a, b, d} := fun t ht hcard hsub ↦ by
    rw [← hins_eq c, ← hins_eq d]
    exact huniq_ins t (mem_octComplex_card_three_iff.mp ⟨ht, hcard⟩) hsub
  have haff_c : AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c] :=
    hfaces a b c htc hab (fun h ↦ hc (by simp [h])) (fun h ↦ hc (by simp [h]))
  have haff_d : AffineIndependent ℝ ![p₀ a, p₀ b, p₀ d] :=
    hfaces a b d htd hab (fun h ↦ hd (by simp [h])) (fun h ↦ hd (by simp [h]))
  obtain ⟨hab_mem, hac_mem, hbc_mem, _⟩ := edges_mem_of_mem_octTriangles htc
  obtain ⟨_, had_mem, hbd_mem, _⟩ := edges_mem_of_mem_octTriangles htd
  have heq_ang : ∀ q : Fin 6 → EuclideanSpace ℝ (Fin 3),
      edgeDihedralAngle octComplex q {a, b} = dihedralAngle (q a) (q b) (q c) (q d) :=
    fun q ↦ edgeDihedralAngle_eq octComplex q hab hcd hc hd
      (mem_octComplex_of_mem_octTriangles htc) (mem_octComplex_of_mem_octTriangles htd) huniq
  have hθ0 : dihedralAngle (p₀ a) (p₀ b) (p₀ c) (p₀ d) = θ := by
    rw [← heq_ang p₀, ← hPα]; exact hθ α (Set.left_mem_Ico.mpr hαβ)
  have hcd_const : ∀ t ∈ Set.Ico α β, dist (P t c) (P t d) = dist (p₀ c) (p₀ d) := fun t ht ↦
    ((dihedralAngle_eq_iff_dist_eq
      (hdist t ht a b hab_mem) (hdist t ht a c hac_mem) (hdist t ht b c hbc_mem)
      (hdist t ht a d had_mem) (hdist t ht b d hbd_mem) haff_c haff_d).mp
      (by rw [hθ0, ← heq_ang (P t), hθ t ht])).symm
  exact bricard_all_diagonals_change hflex hfaces hdihed c d
    (isDiagonal_of_two_octTriangles hab hcd hc hd htc htd) ⟨dist (p₀ c) (p₀ d), hcd_const⟩

end Lemma1

end FlexibleDihedralAngles
