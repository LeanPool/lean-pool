/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/IntersectionLemmas.lean`.
Modified for Lean Pool: module paths and the namespace `SteffenPolyhedron`. -/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Victor Alexandrov and Evgenii Volokitin, "Steffen's flexible polyhedron is embedded. A proof via
symbolic computations", arXiv:2508.02392 (v1; also J. Geom. Graph. 29, No. 1, 79-88, 2025),
https://arxiv.org/abs/2508.02392v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import LeanPool.SteffenPolyhedron.PaperLib.PolyhedronBasic
public import LeanPool.SteffenPolyhedron.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Self-Intersection Reduction and Determinant Criteria (`arXiv:2508.02392`)

Formalization of the polyhedral realization of Steffen's polyhedron $S_0$, the tetrahedral
orientation determinant $g = 6 \mathrm{Vol}$, Plücker identities, Lemma 1, Lemma 2, and the
shared-vertex disjointness test from Sections 2 and 3 of Alexandrov and Volokitin
(`arXiv:2508.02392v1`).

## Main declarations

- `SteffenPolyhedron.steffenPolyhedron`,
  `SteffenPolyhedron.steffenPolyhedron_def`,
  `SteffenPolyhedron.steffenPolyhedron_vertex`,
  `SteffenPolyhedron.steffenPolyhedron_isPolyhedron`.
- `SteffenPolyhedron.tetDet3`,
  `SteffenPolyhedron.tetDet3_def`,
  `SteffenPolyhedron.tetDet3_eq_det3`,
  `SteffenPolyhedron.tetDet3_expand`,
  `SteffenPolyhedron.tetDet3_eq_cross_dot`,
  `SteffenPolyhedron.tetDet3_eq_det4`,
  `SteffenPolyhedron.tetDet3_smul`,
  `SteffenPolyhedron.continuous_tetDet3`,
  `SteffenPolyhedron.tetDet3_self_zero`,
  `SteffenPolyhedron.tetDet3_affine_last`,
  `SteffenPolyhedron.tetDet3_line_last`,
  `SteffenPolyhedron.fivePoint_scalar_id`,
  `SteffenPolyhedron.fivePoint_vector_id`.
- `SteffenPolyhedron.lemma1_not_injective_iff`,
  `SteffenPolyhedron.lemma1_not_embedded_iff`,
  `SteffenPolyhedron.not_injective_iff_edge_triangle_of_isPure_two`.
- `SteffenPolyhedron.lemma2_alpha`,
  `SteffenPolyhedron.lemma2_beta`,
  `SteffenPolyhedron.lemma2_gamma`,
  `SteffenPolyhedron.lemma2_alpha_paper`,
  `SteffenPolyhedron.lemma2_beta_paper`,
  `SteffenPolyhedron.lemma2_gamma_paper`,
  `SteffenPolyhedron.shared_vertex_disjoint_of_tetDet3_ne_zero`.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - `\label{sec2}`: `steffenPolyhedron`, `steffenPolyhedron_isPolyhedron`.
  - Section 3 determinant formulas ($g = 6\mathrm{Vol}$): `tetDet3`, `tetDet3_eq_cross_dot`,
    `tetDet3_eq_det3`, `tetDet3_eq_det4`.
  - `\label{lemma1}`: `lemma1_not_injective_iff` and `lemma1_not_embedded_iff` generalize
    Lemma 1 to complexes of dimension at most two, with no connectedness assumption.
    `not_injective_iff_edge_triangle_of_isPure_two` gives the edge–triangle form for pure
    two-dimensional complexes.
  - `\label{lemma2}`: `lemma2_alpha`, `lemma2_beta`, `lemma2_gamma`, and `*_paper` variants.
  - Section 3 step `<3>`: `shared_vertex_disjoint_of_tetDet3_ne_zero`.

## Formalization Notes

The upstream Lean development generalizes both forms of Lemma 1. See `Errata.lean` for
the corrected choice of $u_2$ in the proof.
-/

namespace SteffenPolyhedron

@[expose] public section

open scoped Matrix

/-! ### Steffen's Polyhedron $S_0$ -/

/-- The barycentric polyhedral map `S₀ : |K| → ℝ³` realizing `steffenComplex` on `steffenVertex`. -/
noncomputable def steffenPolyhedron :
    steffenComplex.Realization → EuclideanSpace ℝ (Fin 3) :=
  steffenComplex.polyhedralMap steffenVertex

/-- Definitional equation for `SteffenPolyhedron.steffenPolyhedron`. -/
theorem steffenPolyhedron_def :
    steffenPolyhedron = steffenComplex.polyhedralMap steffenVertex := rfl

/-- Evaluating `steffenPolyhedron` on vertex `i` recovers `steffenVertex i`. -/
@[simp, grind =]
theorem steffenPolyhedron_vertex (i : Fin 9) :
    steffenPolyhedron (steffenComplex.vertex i) = steffenVertex i := by
  rw [steffenPolyhedron_def, steffenComplex.polyhedralMap_vertex]

/-- `steffenPolyhedron` satisfies `AbstractSimplicialComplex.IsPolyhedron`. -/
theorem steffenPolyhedron_isPolyhedron :
    steffenComplex.IsPolyhedron steffenPolyhedron := by
  rw [steffenPolyhedron_def, steffenComplex.isPolyhedron_polyhedralMap_iff]
  exact steffenVertex_affineIndependent_of_mem_steffenComplex

/-! ### Tetrahedral Determinant $g = 6\mathrm{Vol}$ and Plücker Identities -/

/-- Six times the signed volume of the tetrahedron `(x₀, x₁, x₂, x₃)` in `ℝ³`, corresponding to
$g(x_0, x_1, x_2, x_3) = 6\mathrm{Vol}(x_0, x_1, x_2, x_3)$. -/
noncomputable def tetDet3 (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  6 * EuclideanGeometry.signedTetVolume ![x₀.ofLp, x₁.ofLp, x₂.ofLp, x₃.ofLp]

/-- Definitional equation for `SteffenPolyhedron.tetDet3`. -/
theorem tetDet3_def (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₃ =
      6 * EuclideanGeometry.signedTetVolume ![x₀.ofLp, x₁.ofLp, x₂.ofLp, x₃.ofLp] := rfl

/-- $3 \times 3$ difference-row determinant formula for `tetDet3`. -/
theorem tetDet3_eq_det3 (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₃ =
      Matrix.det ![(x₁ - x₀).ofLp, (x₂ - x₀).ofLp, (x₃ - x₀).ofLp] := by
  rw [tetDet3_def, EuclideanGeometry.signedTetVolume_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_sub]
  ring

/-- Explicit coordinate expansion of `tetDet3` in terms of difference vectors. -/
theorem tetDet3_expand (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₃ =
      (x₁ 0 - x₀ 0) * ((x₂ 1 - x₀ 1) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 1 - x₀ 1)) -
      (x₁ 1 - x₀ 1) * ((x₂ 0 - x₀ 0) * (x₃ 2 - x₀ 2) - (x₂ 2 - x₀ 2) * (x₃ 0 - x₀ 0)) +
      (x₁ 2 - x₀ 2) * ((x₂ 0 - x₀ 0) * (x₃ 1 - x₀ 1) - (x₂ 1 - x₀ 1) * (x₃ 0 - x₀ 0)) := by
  rw [tetDet3_eq_det3, det3_of_fn]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-- Cross-dot mixed product formula `((x₁ - x₀) × (x₂ - x₀)) · (x₃ - x₀)` for `tetDet3`. -/
theorem tetDet3_eq_cross_dot (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₃ =
      crossProduct (x₁ - x₀).ofLp (x₂ - x₀).ofLp ⬝ᵥ (x₃ - x₀).ofLp := by
  rw [tetDet3_expand]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Homogeneous $4 \times 4$ determinant formula for `tetDet3`. -/
theorem tetDet3_eq_det4 (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₃ =
      Matrix.det ![![1, x₀ 0, x₀ 1, x₀ 2], ![1, x₁ 0, x₁ 1, x₁ 2],
        ![1, x₂ 0, x₂ 1, x₂ 2], ![1, x₃ 0, x₃ 1, x₃ 2]] := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![1, x₀ 0, x₀ 1, x₀ 2],
    ![1, x₁ 0, x₁ 1, x₁ 2], ![1, x₂ 0, x₂ 1, x₂ 2], ![1, x₃ 0, x₃ 1, x₃ 2]]
  change tetDet3 x₀ x₁ x₂ x₃ = Matrix.det M
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
  have hsub (j : Fin 4) := Matrix.det_fin_three (M.submatrix Fin.succ j.succAbove)
  rw [hsub 0, hsub 1, hsub 2, hsub 3]
  have hs : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧
      (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 ∧ Fin.succ (2 : Fin 3) = 3 ∧
      ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧
      ((2 : Fin 4) : ℕ) = 2 ∧ ((3 : Fin 4) : ℕ) = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs]
  rw [tetDet3_expand]
  ring

/-- Positive homogeneity of `tetDet3` under uniform scaling of all four points. -/
theorem tetDet3_smul (c : ℝ) (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 (c • x₀) (c • x₁) (c • x₂) (c • x₃) = c ^ 3 * tetDet3 x₀ x₁ x₂ x₃ := by
  simp only [tetDet3_expand, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Continuity of `tetDet3` as a function of a parameter when each vertex moves continuously. -/
theorem continuous_tetDet3 {T : Type*} [TopologicalSpace T]
    {a b c d : T → EuclideanSpace ℝ (Fin 3)}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t ↦ tetDet3 (a t) (b t) (c t) (d t)) := by
  have hcomp : (fun t ↦ tetDet3 (a t) (b t) (c t) (d t)) = fun t ↦
      (b t 0 - a t 0) * ((c t 1 - a t 1) * (d t 2 - a t 2) -
        (c t 2 - a t 2) * (d t 1 - a t 1)) -
      (b t 1 - a t 1) * ((c t 0 - a t 0) * (d t 2 - a t 2) -
        (c t 2 - a t 2) * (d t 0 - a t 0)) +
      (b t 2 - a t 2) * ((c t 0 - a t 0) * (d t 1 - a t 1) -
        (c t 1 - a t 1) * (d t 0 - a t 0)) := by
    funext t
    exact tetDet3_expand (a t) (b t) (c t) (d t)
  rw [hcomp]
  have coord {f : T → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (k : Fin 3) :
      Continuous (fun t ↦ f t k) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp hf
  have ca0 := coord ha 0
  have ca1 := coord ha 1
  have ca2 := coord ha 2
  have cb0 := coord hb 0
  have cb1 := coord hb 1
  have cb2 := coord hb 2
  have cc0 := coord hc 0
  have cc1 := coord hc 1
  have cc2 := coord hc 2
  have cd0 := coord hd 0
  have cd1 := coord hd 1
  have cd2 := coord hd 2
  fun_prop

/-- `tetDet3` vanishes whenever the fourth argument repeats any of the first three. -/
@[simp]
theorem tetDet3_self_zero (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 x₀ x₁ x₂ x₀ = 0 ∧ tetDet3 x₀ x₁ x₂ x₁ = 0 ∧ tetDet3 x₀ x₁ x₂ x₂ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [tetDet3_expand]; ring)

/-- Affine linearity of `tetDet3` in its fourth argument over finite affine combinations. -/
theorem tetDet3_affine_last {κ : Type*} (s : Finset κ) (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3))
    (p : κ → EuclideanSpace ℝ (Fin 3)) (w : κ → ℝ) (hsum : ∑ i ∈ s, w i = 1) :
    tetDet3 x₀ x₁ x₂ (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * tetDet3 x₀ x₁ x₂ (p i) := by
  have heq : (∑ i ∈ s, w i • p i) - x₀ = ∑ i ∈ s, w i • (p i - x₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  have hvec (k : Fin 3) : ((∑ i ∈ s, w i • p i) k - x₀ k) =
      ∑ i ∈ s, w i * (p i k - x₀ k) := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q k) heq
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  let c : Fin 3 → ℝ := crossProduct (x₁ - x₀).ofLp (x₂ - x₀).ofLp
  calc
    tetDet3 x₀ x₁ x₂ (∑ i ∈ s, w i • p i)
        = ∑ k : Fin 3, c k * ∑ i ∈ s, w i * (p i k - x₀ k) := by
          simp only [tetDet3_eq_cross_dot, dotProduct, WithLp.ofLp_sub, Pi.sub_apply, hvec, c]
    _ = ∑ k : Fin 3, ∑ i ∈ s, c k * (w i * (p i k - x₀ k)) := by
          simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ k : Fin 3, w i * (c k * (p i k - x₀ k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i ∈ s, w i * tetDet3 x₀ x₁ x₂ (p i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, tetDet3_eq_cross_dot]
          rfl

/-- Affine linearity of `tetDet3` along a segment `(1 - t) • z₀ + t • z₁` in its fourth slot. -/
theorem tetDet3_line_last (x₀ x₁ x₂ z₀ z₁ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    tetDet3 x₀ x₁ x₂ ((1 - t) • z₀ + t • z₁) =
      (1 - t) * tetDet3 x₀ x₁ x₂ z₀ + t * tetDet3 x₀ x₁ x₂ z₁ := by
  simp only [tetDet3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Five-point scalar Plücker identity relating the four tetrahedral determinants of
`(z₁, z₂, y₁, y₂, y₃)`. -/
theorem fivePoint_scalar_id (z₁ z₂ y₁ y₂ y₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 z₁ z₂ y₂ y₃ + tetDet3 z₁ z₂ y₃ y₁ + tetDet3 z₁ z₂ y₁ y₂ =
      tetDet3 y₁ y₂ y₃ z₂ - tetDet3 y₁ y₂ y₃ z₁ := by
  simp only [tetDet3_expand]
  ring

/-- Five-point vector Plücker identity expressing the weighted combination of `y₁, y₂, y₃`
in terms of `z₁, z₂`. -/
theorem fivePoint_vector_id (z₁ z₂ y₁ y₂ y₃ : EuclideanSpace ℝ (Fin 3)) :
    tetDet3 z₁ z₂ y₂ y₃ • y₁ + tetDet3 z₁ z₂ y₃ y₁ • y₂ + tetDet3 z₁ z₂ y₁ y₂ • y₃ =
      tetDet3 y₁ y₂ y₃ z₂ • z₁ - tetDet3 y₁ y₂ y₃ z₁ • z₂ := by
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, tetDet3_expand] <;>
    ring

/-! ### Lemma 1: Reduction of Self-Intersection to Low-Dimensional Simplices -/

private noncomputable def realizationOfWeights {ι : Type*}
    (K : AbstractSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K) (α : σ → ℝ)
    (hnn : ∀ i : σ, 0 ≤ α i) (hsum : ∑ i : σ, α i = 1) : K.Realization := by
  classical
  let w : ι →₀ ℝ := ∑ i : σ, Finsupp.single i.val (α i)
  have hw_apply : ∀ x : ι, w x = if hx : x ∈ σ then α ⟨x, hx⟩ else 0 := by
    intro x
    simp only [w, sum_apply, Finsupp.single_apply]
    by_cases hx : x ∈ σ
    · simp only [hx, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro b _ hbx
        have hne : b.val ≠ x := fun h ↦ hbx (Subtype.ext h)
        simp only [hne.symm, ↓reduceIte]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [hx, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.val ≠ x := fun h ↦ hx (h ▸ b.property)
      simp only [hne.symm, ↓reduceIte]
  have hwnn : ∀ x : ι, 0 ≤ w x := fun x ↦ by
    rw [hw_apply]
    split_ifs with hx
    · exact hnn ⟨x, hx⟩
    · exact le_rfl
  have hwsupp : w.support ⊆ σ := by
    intro x hx
    rw [Finsupp.mem_support_iff, hw_apply] at hx
    split_ifs at hx with hxσ
    · exact hxσ
    · exact (hx rfl).elim
  have hwsum : w.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset w hwsupp _ (fun _ _ ↦ rfl), ← Finset.sum_coe_sort σ]
    simpa [hw_apply] using hsum
  have hwmem : w ∈ (K.standardGeometricComplex).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨σ, hσ, ?_⟩
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    exact ⟨hwnn, hwsum, hwsupp⟩
  exact ⟨w, hwmem⟩

private lemma realizationOfWeights_apply_mem {ι : Type*}
    (K : AbstractSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K) (α : σ → ℝ)
    (hnn : ∀ i : σ, 0 ≤ α i) (hsum : ∑ i : σ, α i = 1) {x : ι} (hx : x ∈ σ) :
    (realizationOfWeights K hσ α hnn hsum).val x = α ⟨x, hx⟩ := by
  classical
  dsimp only [realizationOfWeights]
  rw [sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single ⟨x, hx⟩]
  · simp
  · intro b _ hbx
    have hne : b.val ≠ x := fun h ↦ hbx (Subtype.ext h)
    simp only [hne.symm, ↓reduceIte]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma realizationOfWeights_apply_notMem {ι : Type*}
    (K : AbstractSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K) (α : σ → ℝ)
    (hnn : ∀ i : σ, 0 ≤ α i) (hsum : ∑ i : σ, α i = 1) {x : ι} (hx : x ∉ σ) :
    (realizationOfWeights K hσ α hnn hsum).val x = 0 := by
  classical
  dsimp only [realizationOfWeights]
  rw [sum_apply]
  simp only [Finsupp.single_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hne : b.val ≠ x := fun h ↦ hx (h ▸ b.property)
  simp only [hne.symm, ↓reduceIte]

private lemma polyhedralMap_realizationOfWeights {ι : Type*}
    (K : AbstractSimplicialComplex ι) {v : ι → EuclideanSpace ℝ (Fin 3)} {σ : Finset ι}
    (hσ : σ ∈ K) (α : σ → ℝ) (hnn : ∀ i : σ, 0 ≤ α i) (hsum : ∑ i : σ, α i = 1) :
    K.polyhedralMap v (realizationOfWeights K hσ α hnn hsum) = ∑ i : σ, α i • v i.val := by
  let u := realizationOfWeights K hσ α hnn hsum
  have hsupp : u.val.support ⊆ σ := by
    intro x hx
    by_contra hxσ
    exact (Finsupp.mem_support_iff.mp hx)
      (realizationOfWeights_apply_notMem K hσ α hnn hsum hxσ)
  rw [K.polyhedralMap_def,
    Finsupp.sum_of_support_subset u.val hsupp (fun i r ↦ r • v i) (fun _ _ ↦ zero_smul ℝ _),
    ← Finset.sum_coe_sort σ (fun i ↦ u.val i • v i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [realizationOfWeights_apply_mem K hσ α hnn hsum i.property]

private lemma support_realizationOfWeights_le_two {ι : Type*}
    (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card ≤ 3) (α : σ → ℝ) (hnn : ∀ i : σ, 0 ≤ α i)
    (hsum : ∑ i : σ, α i = 1) (hzero : ∃ i₀ : σ, α i₀ = 0) :
    (realizationOfWeights K hσ α hnn hsum).val.support.card ≤ 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hzero
  have hsub : (realizationOfWeights K hσ α hnn hsum).val.support ⊆ σ.erase i₀.val := by
    intro x hx
    have hxσ : x ∈ σ := by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hx)
        (realizationOfWeights_apply_notMem K hσ α hnn hsum hnot)
    refine Finset.mem_erase.mpr ⟨fun hxe ↦ (Finsupp.mem_support_iff.mp hx) ?_, hxσ⟩
    rw [realizationOfWeights_apply_mem K hσ α hnn hsum hxσ]
    have heq : (⟨x, hxσ⟩ : σ) = i₀ := Subtype.ext hxe
    rw [heq, hi₀]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem i₀.property] at hle
  omega

private lemma boundary_collision_of_realizations {ι : Type*}
    (K : AbstractSimplicialComplex ι) {v : ι → EuclideanSpace ℝ (Fin 3)}
    (w₁ w₂ : K.Realization) (hne : w₁ ≠ w₂) (hmap : K.polyhedralMap v w₁ = K.polyhedralMap v w₂)
    (hcard : w₁.val.support.card ≤ 2 ∨ w₂.val.support.card ≤ 2) :
    ∃ (τ₁ τ₂ : Finset ι), τ₁ ∈ K ∧ τ₂ ∈ K ∧ τ₁.card ≤ 2 ∧
      ∃ u₁ ∈ K.simplexSet τ₁, ∃ u₂ ∈ K.simplexSet τ₂,
        u₁ ≠ u₂ ∧ K.polyhedralMap v u₁ = K.polyhedralMap v u₂ := by
  have hmem₁ : w₁ ∈ K.simplexSet w₁.val.support :=
    (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl
  have hmem₂ : w₂ ∈ K.simplexSet w₂.val.support :=
    (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl
  rcases hcard with hcard₁ | hcard₂
  · exact ⟨w₁.val.support, w₂.val.support, K.support_mem w₁, K.support_mem w₂, hcard₁,
      w₁, hmem₁, w₂, hmem₂, hne, hmap⟩
  · exact ⟨w₂.val.support, w₁.val.support, K.support_mem w₂, K.support_mem w₁, hcard₂,
      w₂, hmem₂, w₁, hmem₁, hne.symm, hmap.symm⟩

private lemma exists_boundary_collision_of_weights {ι : Type*}
    (K : AbstractSimplicialComplex ι) {v : ι → EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : Finset ι} (hσ₁ : σ₁ ∈ K) (hσ₂ : σ₂ ∈ K)
    (hc₁ : σ₁.card = 3) (hc₂ : σ₂.card = 3)
    (haff₂ : AffineIndependent ℝ (fun j : σ₂ ↦ v j.val))
    {α₀ : σ₁ → ℝ} {β₀ : σ₂ → ℝ}
    (hα_pos : ∀ i, 0 < α₀ i) (hα_sum : ∑ i, α₀ i = 1)
    (hβ_pos : ∀ j, 0 < β₀ j) (hβ_sum : ∑ j, β₀ j = 1)
    (heqv : ∑ i, α₀ i • v i.val = ∑ j, β₀ j • v j.val)
    (hne_u : (∃ i : σ₁, i.val ∉ σ₂) ∨
      (∃ h : σ₁ ⊆ σ₂, ∃ i : σ₁, α₀ i ≠ β₀ ⟨i.val, h i.property⟩)) :
    ∃ (τ₁ τ₂ : Finset ι), τ₁ ∈ K ∧ τ₂ ∈ K ∧ τ₁.card ≤ 2 ∧
      ∃ w₁ ∈ K.simplexSet τ₁, ∃ w₂ ∈ K.simplexSet τ₂,
        w₁ ≠ w₂ ∧ K.polyhedralMap v w₁ = K.polyhedralMap v w₂ := by
  classical
  let Ψ : (σ₁ → ℝ) × (σ₂ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
    { toFun := fun p ↦
        (∑ i : σ₁, p.1 i • v i.val - ∑ j : σ₂, p.2 j • v j.val,
          ∑ i : σ₁, p.1 i, ∑ j : σ₂, p.2 j)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          Prod.mk_add_mk]
        ext
        · simp; ring
        · simp
        · simp
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, ← Finset.mul_sum, smul_sub, RingHom.id_apply, Prod.smul_mk] }
  have hfin_dom : Module.finrank ℝ ((σ₁ → ℝ) × (σ₂ → ℝ)) = 6 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hc₁, hc₂]
  have hfin_cod : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) = 5 := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hnot_inj : ¬ Function.Injective Ψ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨p, q, hpq, hpq_ne⟩ := hnot_inj
  let ξ : σ₁ → ℝ := p.1 - q.1
  let η : σ₂ → ℝ := p.2 - q.2
  have hΨ : Ψ (ξ, η) = 0 := by
    change Ψ (p - q) = 0
    rw [map_sub, hpq, sub_self]
  have hlin : ∑ i : σ₁, ξ i • v i.val = ∑ j : σ₂, η j • v j.val :=
    sub_eq_zero.mp (congrArg Prod.fst hΨ)
  have hsξ : ∑ i : σ₁, ξ i = 0 := congrArg (fun z ↦ z.2.1) hΨ
  have hsη : ∑ j : σ₂, η j = 0 := congrArg (fun z ↦ z.2.2) hΨ
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have hs0 : ∑ j : σ₂, η j • v j.val = 0 := by
      rw [← hlin, h0]
      simp
    have hsum1 : ∑ j : σ₂, (β₀ j + η j) = 1 := by
      rw [Finset.sum_add_distrib, hβ_sum, hsη, add_zero]
    have hcomb : Finset.univ.affineCombination ℝ (fun j : σ₂ ↦ v j.val) (fun j ↦ β₀ j + η j) =
        Finset.univ.affineCombination ℝ (fun j : σ₂ ↦ v j.val) β₀ := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum1,
        Finset.univ.affineCombination_eq_linear_combination _ _ hβ_sum]
      simp_rw [add_smul, Finset.sum_add_distrib, hs0, add_zero]
    have hη0 : η = 0 := funext fun j ↦ by
      have heq := (haff₂.affineCombination_eq_iff_eq hsum1 hβ_sum).mp hcomb j (Finset.mem_univ j)
      exact add_eq_left.mp heq
    apply hpq_ne
    ext i <;> [exact sub_eq_zero.mp (congrFun h0 i); exact sub_eq_zero.mp (congrFun hη0 i)]
  have exists_neg {f : σ₁ → ℝ} (hne : f ≠ 0) (hs : ∑ i, f i = 0) :
      ∃ i, f i < 0 := by
    by_contra h
    push Not at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h i).mp hs
    exact hne (funext fun i ↦ hzero i (Finset.mem_univ i))
  have step_dir (ξ' : σ₁ → ℝ) (η' : σ₂ → ℝ) (hlin' : ∑ i, ξ' i • v i.val = ∑ j, η' j • v j.val)
      (hsξ' : ∑ i, ξ' i = 0) (hsη' : ∑ j, η' j = 0)
      (hneg₁ : ∃ i, ξ' i < 0) :
      ∃ t > 0,
        let α := fun i ↦ α₀ i + t * ξ' i
        let β := fun j ↦ β₀ j + t * η' j
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
          (∀ j, 0 ≤ β j) ∧ (∑ j, β j = 1) ∧
          ((∃ i, α i = 0) ∨ (∃ j, β j = 0)) ∧
          ∑ i, α i • v i.val = ∑ j, β j • v j.val := by
    let S₁ := (Finset.univ.filter fun i : σ₁ ↦ ξ' i < 0).image (fun i ↦ α₀ i / (-ξ' i))
    let S₂ := (Finset.univ.filter fun j : σ₂ ↦ η' j < 0).image (fun j ↦ β₀ j / (-η' j))
    let S := S₁ ∪ S₂
    have hSne : S.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hneg₁
      exact ⟨α₀ i₀ / (-ξ' i₀), Finset.mem_union_left S₂
        (Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, rfl⟩)⟩
    let t := S.min' hSne
    have ht_mem : t ∈ S := Finset.min'_mem S hSne
    have ht_pos : 0 < t := by
      rcases Finset.mem_union.mp ht_mem with h1 | h2
      · obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp h1
        have hlt := (Finset.mem_filter.mp hi).2
        rw [← hit]
        exact div_pos (hα_pos i) (neg_pos.mpr hlt)
      · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h2
        have hlt := (Finset.mem_filter.mp hj).2
        rw [← hjt]
        exact div_pos (hβ_pos j) (neg_pos.mpr hlt)
    refine ⟨t, ht_pos, fun i ↦ ?_, ?_, fun j ↦ ?_, ?_, ?_, ?_⟩
    · by_cases hi : ξ' i < 0
      · have hle : t ≤ α₀ i / (-ξ' i) := Finset.min'_le S _ (Finset.mem_union_left S₂
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩))
        have hmul := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
        linarith
      · have hge : 0 ≤ ξ' i := not_lt.mp hi
        nlinarith [hα_pos i]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hα_sum, hsξ', mul_zero, add_zero]
    · by_cases hj : η' j < 0
      · have hle : t ≤ β₀ j / (-η' j) := Finset.min'_le S _ (Finset.mem_union_right S₁
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
        have hmul := (le_div_iff₀ (neg_pos.mpr hj)).mp hle
        linarith
      · have hge : 0 ≤ η' j := not_lt.mp hj
        nlinarith [hβ_pos j]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hβ_sum, hsη', mul_zero, add_zero]
    · rcases Finset.mem_union.mp ht_mem with h1 | h2
      · left
        obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp h1
        have hne : ξ' i ≠ 0 := (Finset.mem_filter.mp hi).2.ne
        refine ⟨i, ?_⟩
        rw [← hit]
        have : α₀ i + (α₀ i / (-ξ' i)) * ξ' i = 0 := by field_simp [hne]; ring
        exact this
      · right
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h2
        have hne : η' j ≠ 0 := (Finset.mem_filter.mp hj).2.ne
        refine ⟨j, ?_⟩
        rw [← hjt]
        have : β₀ j + (β₀ j / (-η' j)) * η' j = 0 := by field_simp [hne]; ring
        exact this
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, heqv, hlin']
  obtain ⟨t₁, ht₁, hα₁, hsα₁, hβ₁, hsβ₁, hz₁, heq₁⟩ :=
    step_dir ξ η hlin hsξ hsη (exists_neg hξ_ne hsξ)
  have hlin_neg : ∑ i : σ₁, (-ξ i) • v i.val = ∑ j : σ₂, (-η j) • v j.val := by
    simp only [neg_smul, Finset.sum_neg_distrib, hlin]
  have hsξ_neg : ∑ i : σ₁, -ξ i = 0 := by
    rw [Finset.sum_neg_distrib, hsξ, neg_zero]
  have hsη_neg : ∑ j : σ₂, -η j = 0 := by
    rw [Finset.sum_neg_distrib, hsη, neg_zero]
  obtain ⟨t₂, ht₂, hα₂, hsα₂, hβ₂, hsβ₂, hz₂, heq₂⟩ :=
    step_dir (-ξ) (-η) hlin_neg hsξ_neg hsη_neg
      (exists_neg (neg_ne_zero.mpr hξ_ne) hsξ_neg)
  let w₁p := realizationOfWeights K hσ₁ _ hα₁ hsα₁
  let w₂p := realizationOfWeights K hσ₂ _ hβ₁ hsβ₁
  let w₁m := realizationOfWeights K hσ₁ _ hα₂ hsα₂
  let w₂m := realizationOfWeights K hσ₂ _ hβ₂ hsβ₂
  by_cases hneq_p : w₁p ≠ w₂p
  · have hf_eq : K.polyhedralMap v w₁p = K.polyhedralMap v w₂p := by
      dsimp [w₁p, w₂p]
      rw [polyhedralMap_realizationOfWeights, polyhedralMap_realizationOfWeights]
      exact heq₁
    exact boundary_collision_of_realizations K w₁p w₂p hneq_p hf_eq
      (hz₁.imp (support_realizationOfWeights_le_two K hσ₁ hc₁.le _ hα₁ hsα₁)
        (support_realizationOfWeights_le_two K hσ₂ hc₂.le _ hβ₁ hsβ₁))
  · push Not at hneq_p
    have hneq_m : w₁m ≠ w₂m := by
      intro heqm
      have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
      rcases hne_u with ⟨i₀, hi₀⟩ | ⟨hsub, i₀, hi₀⟩
      · have h1 := congrArg (fun u : K.Realization ↦ u.val i₀.val) hneq_p
        have h2 := congrArg (fun u : K.Realization ↦ u.val i₀.val) heqm
        dsimp [w₁p, w₂p, w₁m, w₂m] at h1 h2
        rw [realizationOfWeights_apply_mem _ _ _ _ _ i₀.property,
          realizationOfWeights_apply_notMem _ _ _ _ _ hi₀] at h1 h2
        have hc : (t₁ + t₂) * α₀ i₀ = 0 := by linear_combination t₂ * h1 + t₁ * h2
        exact (hα_pos i₀).ne' ((mul_eq_zero.mp hc).resolve_left hsum_pos.ne')
      · have hi₂ : i₀.val ∈ σ₂ := hsub i₀.property
        have h1 := congrArg (fun u : K.Realization ↦ u.val i₀.val) hneq_p
        have h2 := congrArg (fun u : K.Realization ↦ u.val i₀.val) heqm
        dsimp [w₁p, w₂p, w₁m, w₂m] at h1 h2
        rw [realizationOfWeights_apply_mem _ _ _ _ _ i₀.property,
          realizationOfWeights_apply_mem _ _ _ _ _ hi₂] at h1 h2
        have hc : (t₁ + t₂) * α₀ i₀ = (t₁ + t₂) * β₀ ⟨i₀.val, hi₂⟩ := by
          linear_combination t₂ * h1 + t₁ * h2
        exact hi₀ (mul_left_cancel₀ hsum_pos.ne' hc)
    have hf_eq : K.polyhedralMap v w₁m = K.polyhedralMap v w₂m := by
      dsimp [w₁m, w₂m]
      rw [polyhedralMap_realizationOfWeights, polyhedralMap_realizationOfWeights]
      exact heq₂
    exact boundary_collision_of_realizations K w₁m w₂m hneq_m hf_eq
      (hz₂.imp (support_realizationOfWeights_le_two K hσ₁ hc₁.le _ hα₂ hsα₂)
        (support_realizationOfWeights_le_two K hσ₂ hc₂.le _ hβ₂ hsβ₂))

/-- **Lemma 1 (injectivity form)**: on any abstract simplicial complex `K` of dimension `≤ 2`,
a polyhedron `f : |K| → ℝ³` fails to be injective if and only if there exist simplices `σ₁, σ₂ ∈ K`
with `σ₁.card ≤ 2` (equivalently, `dim σ₁ ≤ 1`) and distinct points `u₁ ∈ Δ_{σ₁}`, `u₂ ∈ Δ_{σ₂}`
such that `f u₁ = f u₂`.
No connectedness of `K` is assumed; this generalizes the paper's statement. -/
theorem lemma1_not_injective_iff {ι : Type*} (K : AbstractSimplicialComplex ι)
    (hdim : K.dimension ≤ 2) {f : K.Realization → EuclideanSpace ℝ (Fin 3)}
    (hf : K.IsPolyhedron f) :
    ¬ Function.Injective f ↔
      ∃ (σ₁ σ₂ : Finset ι), σ₁ ∈ K ∧ σ₂ ∈ K ∧ σ₁.card ≤ 2 ∧
        ∃ u₁ ∈ K.simplexSet σ₁, ∃ u₂ ∈ K.simplexSet σ₂, u₁ ≠ u₂ ∧ f u₁ = f u₂ := by
  classical
  constructor
  · intro hnot
    rw [Function.not_injective_iff] at hnot
    obtain ⟨u₁, u₂, heq, hne⟩ := hnot
    obtain ⟨haff, hfeq⟩ := K.isPolyhedron_iff_eq_polyhedralMap.mp hf
    let v : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ f (K.vertex i)
    let σ₁ : Finset ι := u₁.val.support
    let σ₂ : Finset ι := u₂.val.support
    have hσ₁ : σ₁ ∈ K := K.support_mem u₁
    have hσ₂ : σ₂ ∈ K := K.support_mem u₂
    have card_le_three : ∀ σ ∈ K, σ.card ≤ 3 := fun σ hσ ↦ by
      have hle := AbstractSimplicialComplex.dimension_le_iff.mp hdim σ hσ
      have hnat : σ.card - 1 ≤ 2 := by exact_mod_cast hle
      omega
    have hc₁ : σ₁.card ≤ 3 := card_le_three σ₁ hσ₁
    have hc₂ : σ₂.card ≤ 3 := card_le_three σ₂ hσ₂
    by_cases h1 : σ₁.card ≤ 2
    · exact ⟨σ₁, σ₂, hσ₁, hσ₂, h1, u₁, (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl,
        u₂, (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl, hne, heq⟩
    · by_cases h2 : σ₂.card ≤ 2
      · exact ⟨σ₂, σ₁, hσ₂, hσ₁, h2, u₂, (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl,
          u₁, (K.mem_simplexSet_iff _ _).mpr Finset.Subset.rfl, hne.symm, heq.symm⟩
      · have hc₁3 : σ₁.card = 3 := by omega
        have hc₂3 : σ₂.card = 3 := by omega
        let α₀ : σ₁ → ℝ := fun i ↦ u₁.val i.val
        let β₀ : σ₂ → ℝ := fun j ↦ u₂.val j.val
        have hα_pos : ∀ i : σ₁, 0 < α₀ i := fun i ↦
          AbstractSimplicialComplex.Realization.pos_of_mem_support K u₁ i.property
        have hβ_pos : ∀ j : σ₂, 0 < β₀ j := fun j ↦
          AbstractSimplicialComplex.Realization.pos_of_mem_support K u₂ j.property
        have hα_sum : ∑ i : σ₁, α₀ i = 1 := by
          rw [Finset.sum_coe_sort σ₁ (fun x ↦ u₁.val x)]
          exact (Finsupp.sum_of_support_subset u₁.val Finset.Subset.rfl _
            (fun _ _ ↦ rfl)).symm.trans (AbstractSimplicialComplex.Realization.sum_eq_one K u₁)
        have hβ_sum : ∑ j : σ₂, β₀ j = 1 := by
          rw [Finset.sum_coe_sort σ₂ (fun x ↦ u₂.val x)]
          exact (Finsupp.sum_of_support_subset u₂.val Finset.Subset.rfl _
            (fun _ _ ↦ rfl)).symm.trans (AbstractSimplicialComplex.Realization.sum_eq_one K u₂)
        have hpoly_val (u : K.Realization) :
            K.polyhedralMap v u = ∑ i : u.val.support, u.val i.val • v i.val := by
          rw [K.polyhedralMap_def,
            Finsupp.sum_of_support_subset u.val Finset.Subset.rfl (fun i r ↦ r • v i)
              (fun _ _ ↦ zero_smul ℝ _),
            ← Finset.sum_coe_sort u.val.support (fun x ↦ u.val x • v x)]
        have heqv : ∑ i : σ₁, α₀ i • v i.val = ∑ j : σ₂, β₀ j • v j.val := by
          rw [← hpoly_val u₁, ← hpoly_val u₂, ← hfeq, heq]
        have hne_u :
            (∃ i : σ₁, i.val ∉ σ₂) ∨
              (∃ h : σ₁ ⊆ σ₂, ∃ i : σ₁, α₀ i ≠ β₀ ⟨i.val, h i.property⟩) := by
          by_cases hsub : σ₁ ⊆ σ₂
          · right
            refine ⟨hsub, ?_⟩
            by_contra h
            push Not at h
            have heqσ : σ₁ = σ₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
            apply hne
            apply Subtype.ext
            ext x
            by_cases hx₁ : x ∈ σ₁
            · exact h ⟨x, hx₁⟩
            · have hx₂ : x ∉ σ₂ := fun hm ↦ hx₁ (heqσ ▸ hm)
              rw [Finsupp.notMem_support_iff.mp hx₁, Finsupp.notMem_support_iff.mp hx₂]
          · rw [Finset.not_subset] at hsub
            obtain ⟨x, hx1, hx2⟩ := hsub
            exact Or.inl ⟨⟨x, hx1⟩, hx2⟩
        obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hcτ₁, w₁, hw₁, w₂, hw₂, hwne, hweq⟩ :=
          exists_boundary_collision_of_weights K (v := v) hσ₁ hσ₂ hc₁3 hc₂3
            (haff σ₂ hσ₂) hα_pos hα_sum hβ_pos hβ_sum heqv hne_u
        exact ⟨τ₁, τ₂, hτ₁, hτ₂, hcτ₁, w₁, hw₁, w₂, hw₂, hwne, by rw [hfeq]; exact hweq⟩
  · rintro ⟨_, _, _, _, _, u₁, _, u₂, _, hne, heq⟩ hinj
    exact hne (hinj heq)

/-- Embeddedness form of Lemma 1 for complexes of dimension at most two, with no
connectedness assumption. Non-embeddedness is equivalent to two distinct points with the
same image, one on a simplex with at most two vertices. -/
theorem lemma1_not_embedded_iff {ι : Type*} (K : AbstractSimplicialComplex ι)
    (hdim : K.dimension ≤ 2) {f : K.Realization → EuclideanSpace ℝ (Fin 3)}
    (hf : K.IsPolyhedron f) :
    ¬ K.IsEmbeddedPolyhedron f ↔
      ∃ (σ₁ σ₂ : Finset ι), σ₁ ∈ K ∧ σ₂ ∈ K ∧ σ₁.card ≤ 2 ∧
        ∃ u₁ ∈ K.simplexSet σ₁, ∃ u₂ ∈ K.simplexSet σ₂, u₁ ≠ u₂ ∧ f u₁ = f u₂ := by
  rw [K.isEmbeddedPolyhedron_iff, not_and, imp_iff_right hf]
  exact lemma1_not_injective_iff K hdim hf

/-- Pure $2$-dimensional edge-triangle refinement of Lemma 1: when `K` is pure of dimension `2`,
non-injectivity of a polyhedron `f : |K| → ℝ³` reduces to a pair `(δ, Δ)` with `δ` an edge
(`δ.card = 2`), `Δ` a triangle (`Δ.card = 3`), `¬ (δ ⊆ Δ)`, and distinct colliding points
`u₁ ∈ Δ_δ`, `u₂ ∈ Δ_Δ`. -/
theorem not_injective_iff_edge_triangle_of_isPure_two {ι : Type*}
    (K : AbstractSimplicialComplex ι)
    (hpure : K.toPreAbstractSimplicialComplex.IsPure 2)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f) :
    ¬ Function.Injective f ↔
      ∃ (δ Δ : Finset ι), δ ∈ K ∧ Δ ∈ K ∧ δ.card = 2 ∧ Δ.card = 3 ∧ ¬ (δ ⊆ Δ) ∧
        ∃ u₁ ∈ K.simplexSet δ, ∃ u₂ ∈ K.simplexSet Δ, u₁ ≠ u₂ ∧ f u₁ = f u₂ := by
  classical
  have hdim : K.dimension ≤ 2 := by
    rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    obtain ⟨Δ, hΔ, hsub, hcard⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure σ hσ
    have hle : σ.card ≤ 3 := (Finset.card_le_card hsub).trans (by omega)
    exact_mod_cast (by omega : σ.card - 1 ≤ 2)
  rw [lemma1_not_injective_iff K hdim hf]
  constructor
  · rintro ⟨σ₁, σ₂, hσ₁, hσ₂, hc₁, u₁, hu₁, u₂, hu₂, hne, heq⟩
    obtain ⟨Δ₁, hΔ₁, hsub₁, hcΔ₁⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure σ₁ hσ₁
    obtain ⟨Δ₂, hΔ₂, hsub₂, hcΔ₂⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure σ₂ hσ₂
    have hu₂' : u₂ ∈ K.simplexSet Δ₂ := by
      rw [K.mem_simplexSet_iff] at hu₂ ⊢
      exact Set.Subset.trans hu₂ (Finset.coe_subset.mpr hsub₂)
    have ⟨δ, hδ, hδ_card, hσ₁δ⟩ :
        ∃ δ ∈ K, δ.card = 2 ∧ σ₁ ⊆ δ := by
      have hpos : 0 < σ₁.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ₁).1
      rcases (by omega : σ₁.card = 2 ∨ σ₁.card = 1) with h2 | h1
      · exact ⟨σ₁, hσ₁, h2, Finset.Subset.rfl⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        have haΔ : a ∈ Δ₁ := hsub₁ (Finset.mem_singleton_self a)
        have her : (Δ₁.erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem haΔ]
          omega
        obtain ⟨b, hb⟩ := her
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbΔ : b ∈ Δ₁ := (Finset.mem_erase.mp hb).2
        let δ : Finset ι := {a, b}
        have hsubΔ : δ ⊆ Δ₁ := by
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨haΔ, hbΔ⟩
        exact ⟨δ, K.isRelLowerSet_faces.mem_of_le hΔ₁ hsubΔ (Finset.insert_nonempty _ _),
          Finset.card_pair hba.symm, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a _)⟩
    have hu₁' : u₁ ∈ K.simplexSet δ := by
      rw [K.mem_simplexSet_iff] at hu₁ ⊢
      exact Set.Subset.trans hu₁ (Finset.coe_subset.mpr hσ₁δ)
    have hnot_sub : ¬ (δ ⊆ Δ₂) := by
      intro hsub
      have hu₁'' : u₁ ∈ K.simplexSet Δ₂ := by
        rw [K.mem_simplexSet_iff] at hu₁' ⊢
        exact Set.Subset.trans hu₁' (Finset.coe_subset.mpr hsub)
      obtain ⟨haff, hfeq⟩ := K.isPolyhedron_iff_eq_polyhedralMap.mp hf
      have hinj := K.injOn_polyhedralMap_simplexSet (v := fun i ↦ f (K.vertex i))
        (haff Δ₂ hΔ₂) hu₁'' hu₂' (by rw [← hfeq]; exact heq)
      exact hne hinj
    exact ⟨δ, Δ₂, hδ, hΔ₂, hδ_card, by omega, hnot_sub, u₁, hu₁', u₂, hu₂', hne, heq⟩
  · rintro ⟨δ, Δ, hδ, hΔ, hcδ, _, _, u₁, hu₁, u₂, hu₂, hne, heq⟩
    exact ⟨δ, Δ, hδ, hΔ, by omega, u₁, hu₁, u₂, hu₂, hne, heq⟩

/-! ### Lemma 2 and Shared-Vertex Disjointness Criterion -/

private lemma mem_convexHull_two_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b p : E) :
    p ∈ convexHull ℝ ({a, b} : Set E) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, p = (1 - t) • a + t • b := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

private lemma mem_convexHull_three_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y₁ y₂ y₃ p : E) :
    p ∈ convexHull ℝ ({y₁, y₂, y₃} : Set E) ↔
      ∃ (β₁ β₂ β₃ : ℝ), 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ 0 ≤ β₃ ∧ β₁ + β₂ + β₃ = 1 ∧
        p = β₁ • y₁ + β₂ • y₂ + β₃ • y₃ := by
  classical
  constructor
  · intro hp
    obtain ⟨κ, _, w, a, hw₀, hw₁, ha, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
    let c1 : Finset κ := Finset.univ.filter fun i ↦ a i = y₁
    let c2 : Finset κ := Finset.univ.filter fun i ↦ a i ≠ y₁ ∧ a i = y₂
    let c3 : Finset κ := Finset.univ.filter fun i ↦ a i ≠ y₁ ∧ a i ≠ y₂
    refine ⟨∑ i ∈ c1, w i, ∑ i ∈ c2, w i, ∑ i ∈ c3, w i,
      Finset.sum_nonneg fun i _ ↦ hw₀ i, Finset.sum_nonneg fun i _ ↦ hw₀ i,
      Finset.sum_nonneg fun i _ ↦ hw₀ i, ?_, ?_⟩
    · have hpart : ∀ i : κ, w i =
          (if a i = y₁ then w i else 0) +
          (if a i ≠ y₁ ∧ a i = y₂ then w i else 0) +
          (if a i ≠ y₁ ∧ a i ≠ y₂ then w i else 0) := fun i ↦ by
        by_cases h1 : a i = y₁
        · simp [h1]
        · by_cases h2 : a i = y₂
          · have h1' : (a i = y₁) = False := eq_false h1
            have h2' : (a i = y₂) = True := eq_true h2
            simp only [ne_eq, h1', h2', not_false_eq_true, not_true_eq_false, and_true,
              and_false, ↓reduceIte, zero_add, add_zero]
          · simp [h1, h2]
      calc
        ∑ i ∈ c1, w i + ∑ i ∈ c2, w i + ∑ i ∈ c3, w i
            = ∑ i, ((if a i = y₁ then w i else 0) +
                (if a i ≠ y₁ ∧ a i = y₂ then w i else 0) +
                (if a i ≠ y₁ ∧ a i ≠ y₂ then w i else 0)) := by
              simp only [c1, c2, c3, Finset.sum_filter, Finset.sum_add_distrib]
        _ = ∑ i, w i := Finset.sum_congr rfl fun i _ ↦ (hpart i).symm
        _ = 1 := hw₁
    · have hpartv : ∀ i : κ, w i • a i =
          (if a i = y₁ then w i • y₁ else 0) +
          (if a i ≠ y₁ ∧ a i = y₂ then w i • y₂ else 0) +
          (if a i ≠ y₁ ∧ a i ≠ y₂ then w i • y₃ else 0) := fun i ↦ by
        by_cases e1 : a i = y₁
        · simp [e1]
        · by_cases e2 : a i = y₂
          · have e1' : (a i = y₁) = False := eq_false e1
            have e2' : (a i = y₂) = True := eq_true e2
            simp only [ne_eq, e1', e2', not_false_eq_true, not_true_eq_false, and_true,
              and_false, ↓reduceIte, zero_add, add_zero]
            rw [e2]
          · have e3 : a i = y₃ := by simpa [e1, e2] using ha i
            simp only [e1, e2, ne_eq, not_false_eq_true, true_and, ↓reduceIte, zero_add]
            rw [e3]
      calc
        ∑ i, w i • a i
            = ∑ i, ((if a i = y₁ then w i • y₁ else 0) +
                (if a i ≠ y₁ ∧ a i = y₂ then w i • y₂ else 0) +
                (if a i ≠ y₁ ∧ a i ≠ y₂ then w i • y₃ else 0)) :=
              Finset.sum_congr rfl fun i _ ↦ hpartv i
        _ = (∑ i ∈ c1, w i • y₁) + (∑ i ∈ c2, w i • y₂) + (∑ i ∈ c3, w i • y₃) := by
              simp only [c1, c2, c3, Finset.sum_filter, Finset.sum_add_distrib]
        _ = (∑ i ∈ c1, w i) • y₁ + (∑ i ∈ c2, w i) • y₂ + (∑ i ∈ c3, w i) • y₃ := by
              simp only [Finset.sum_smul]
  · rintro ⟨β₁, β₂, β₃, hb₁, hb₂, hb₃, hsum, rfl⟩
    let w : Fin 3 → ℝ := ![β₁, β₂, β₃]
    let pts : Fin 3 → E := ![y₁, y₂, y₃]
    have hmem : (∑ k : Fin 3, w k • pts k) ∈ convexHull ℝ ({y₁, y₂, y₃} : Set E) := by
      refine (convex_convexHull ℝ ({y₁, y₂, y₃} : Set E)).sum_mem ?_ ?_ ?_
      · intro k _; fin_cases k <;> simp [w, hb₁, hb₂, hb₃]
      · simpa [Fin.sum_univ_three, w] using hsum
      · intro k _
        refine subset_convexHull ℝ _ ?_
        fin_cases k <;> simp [pts]
    simpa [Fin.sum_univ_three, w, pts] using hmem

/-- **Lemma 2 ($\alpha$)** (convex-hull form): if `g(y₁, y₂, y₃, z₁) * g(y₁, y₂, y₃, z₂) > 0`,
then the segment `conv{z₁, z₂}` and the triangle `conv{y₁, y₂, y₃}` are disjoint. -/
theorem lemma2_alpha {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < tetDet3 y₁ y₂ y₃ z₁ * tetDet3 y₁ y₂ y₃ z₂) :
    Disjoint (convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))))
      (convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rw [Set.disjoint_left]
  intro p hpz hpy
  obtain ⟨t, ht, rfl⟩ := (mem_convexHull_two_iff z₁ z₂ p).mp hpz
  obtain ⟨β₁, β₂, β₃, _, _, _, hsum, heqy⟩ := (mem_convexHull_three_iff y₁ y₂ y₃ _).mp hpy
  have hy0 : tetDet3 y₁ y₂ y₃ (β₁ • y₁ + β₂ • y₂ + β₃ • y₃) = 0 := by
    have haff := tetDet3_affine_last (Finset.univ : Finset (Fin 3)) y₁ y₂ y₃
      ![y₁, y₂, y₃] ![β₁, β₂, β₃] (by simpa [Fin.sum_univ_three] using hsum)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      (tetDet3_self_zero y₁ y₂ y₃).1, (tetDet3_self_zero y₁ y₂ y₃).2.1,
      (tetDet3_self_zero y₁ y₂ y₃).2.2, mul_zero, add_zero] at haff
    simpa [Fin.sum_univ_three] using haff
  have hz_eq : tetDet3 y₁ y₂ y₃ ((1 - t) • z₁ + t • z₂) = 0 := by
    rw [heqy, hy0]
  rw [tetDet3_line_last] at hz_eq
  rcases ht with ⟨ht0, ht1⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases mul_pos_iff.mp h with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ <;>
    · rcases eq_or_lt_of_le ht0 with rfl | htp
      · linarith
      · nlinarith

/-- **Lemma 2 ($\beta$)** (convex-hull form): if `g(y₁, y₂, y₃, z₁) * g(y₁, y₂, y₃, z₂) < 0` and
`g(z₁, z₂, y₂, y₃)`, `g(z₁, z₂, y₃, y₁)`, `g(z₁, z₂, y₁, y₂)` are nonzero with the same strict sign,
then `conv{z₁, z₂}` and `conv{y₁, y₂, y₃}` have nonempty intersection. -/
theorem lemma2_beta {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (h : tetDet3 y₁ y₂ y₃ z₁ * tetDet3 y₁ y₂ y₃ z₂ < 0)
    (hsame : (0 < tetDet3 z₁ z₂ y₂ y₃ ∧ 0 < tetDet3 z₁ z₂ y₃ y₁ ∧ 0 < tetDet3 z₁ z₂ y₁ y₂) ∨
      (tetDet3 z₁ z₂ y₂ y₃ < 0 ∧ tetDet3 z₁ z₂ y₃ y₁ < 0 ∧ tetDet3 z₁ z₂ y₁ y₂ < 0)) :
    (convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  set g₁ := tetDet3 y₁ y₂ y₃ z₁
  set g₂ := tetDet3 y₁ y₂ y₃ z₂
  set c₁ := tetDet3 z₁ z₂ y₂ y₃
  set c₂ := tetDet3 z₁ z₂ y₃ y₁
  set c₃ := tetDet3 z₁ z₂ y₁ y₂
  have hscal : c₁ + c₂ + c₃ = g₂ - g₁ := fivePoint_scalar_id z₁ z₂ y₁ y₂ y₃
  have hvec : c₁ • y₁ + c₂ • y₂ + c₃ • y₃ = g₂ • z₁ - g₁ • z₂ :=
    fivePoint_vector_id z₁ z₂ y₁ y₂ y₃
  have hgd_ne : g₂ - g₁ ≠ 0 := by
    intro h0
    have heq : g₂ = g₁ := sub_eq_zero.mp h0
    rw [heq] at h
    nlinarith [sq_nonneg g₁]
  let S : ℝ := g₂ - g₁
  let t : ℝ := -g₁ / S
  have h1t : 1 - t = g₂ / S := by
    dsimp [t, S]
    field_simp [hgd_ne]
    ring
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases mul_neg_iff.mp h with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · have hS : S < 0 := by dsimp [S]; linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hS.le,
        (div_le_one_of_neg hS).mpr (by dsimp [S]; linarith)⟩
    · have hS : 0 < S := by dsimp [S]; linarith
      exact ⟨div_nonneg (by linarith) hS.le,
        (div_le_one hS).mpr (by dsimp [S]; linarith)⟩
  let p : EuclideanSpace ℝ (Fin 3) := (1 - t) • z₁ + t • z₂
  have hpz : p ∈ convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
    (mem_convexHull_two_iff z₁ z₂ p).mpr ⟨t, ht_mem, rfl⟩
  have hc_pos : 0 < c₁ / S ∧ 0 < c₂ / S ∧ 0 < c₃ / S := by
    rcases hsame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hS : 0 < S := by dsimp [S]; linarith
      exact ⟨div_pos h1 hS, div_pos h2 hS, div_pos h3 hS⟩
    · have hS : S < 0 := by dsimp [S]; linarith
      exact ⟨div_pos_of_neg_of_neg h1 hS, div_pos_of_neg_of_neg h2 hS, div_pos_of_neg_of_neg h3 hS⟩
  have hcsum : c₁ / S + c₂ / S + c₃ / S = 1 := by
    rw [← add_div, ← add_div, hscal]
    exact div_self hgd_ne
  have hp_eq : p = (c₁ / S) • y₁ + (c₂ / S) • y₂ + (c₃ / S) • y₃ := by
    dsimp [p]
    rw [h1t]
    have hlhs : (g₂ / S) • z₁ + (-g₁ / S) • z₂ = S⁻¹ • (g₂ • z₁ - g₁ • z₂) := by
      simp only [div_eq_inv_mul]
      module
    have hrhs : (c₁ / S) • y₁ + (c₂ / S) • y₂ + (c₃ / S) • y₃ =
        S⁻¹ • (c₁ • y₁ + c₂ • y₂ + c₃ • y₃) := by
      simp only [div_eq_inv_mul]
      module
    rw [hlhs, hrhs, hvec]
  have hpy : p ∈ convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
    (mem_convexHull_three_iff y₁ y₂ y₃ p).mpr
      ⟨c₁ / S, c₂ / S, c₃ / S, hc_pos.1.le, hc_pos.2.1.le, hc_pos.2.2.le, hcsum, hp_eq⟩
  exact ⟨p, hpz, hpy⟩

/-- **Lemma 2 ($\gamma$)** (convex-hull form): if `g(y₁, y₂, y₃, z₁) * g(y₁, y₂, y₃, z₂) < 0` and
`g(z₁, z₂, y₂, y₃)`, `g(z₁, z₂, y₃, y₁)`, `g(z₁, z₂, y₁, y₂)` are nonzero, not all of the same
sign, then `conv{z₁, z₂}` and `conv{y₁, y₂, y₃}` are disjoint. -/
theorem lemma2_gamma {y₁ y₂ y₃ z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (h : tetDet3 y₁ y₂ y₃ z₁ * tetDet3 y₁ y₂ y₃ z₂ < 0)
    (hc1 : tetDet3 z₁ z₂ y₂ y₃ ≠ 0) (hc2 : tetDet3 z₁ z₂ y₃ y₁ ≠ 0)
    (hc3 : tetDet3 z₁ z₂ y₁ y₂ ≠ 0)
    (hnotsame : ¬ ((0 < tetDet3 z₁ z₂ y₂ y₃ ∧ 0 < tetDet3 z₁ z₂ y₃ y₁ ∧
        0 < tetDet3 z₁ z₂ y₁ y₂) ∨
      (tetDet3 z₁ z₂ y₂ y₃ < 0 ∧ tetDet3 z₁ z₂ y₃ y₁ < 0 ∧ tetDet3 z₁ z₂ y₁ y₂ < 0))) :
    Disjoint (convexHull ℝ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 3))))
      (convexHull ℝ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rw [Set.disjoint_left]
  intro p hpz hpy
  obtain ⟨t, _, rfl⟩ := (mem_convexHull_two_iff z₁ z₂ p).mp hpz
  obtain ⟨β₁, β₂, β₃, hb₁, hb₂, hb₃, hsum, heqy⟩ := (mem_convexHull_three_iff y₁ y₂ y₃ _).mp hpy
  set c₁ := tetDet3 z₁ z₂ y₂ y₃
  set c₂ := tetDet3 z₁ z₂ y₃ y₁
  set c₃ := tetDet3 z₁ z₂ y₁ y₂
  have hp_van (q : EuclideanSpace ℝ (Fin 3)) :
      tetDet3 z₁ z₂ q ((1 - t) • z₁ + t • z₂) = 0 := by
    rw [tetDet3_line_last]
    have h1 : tetDet3 z₁ z₂ q z₁ = 0 := by rw [tetDet3_expand]; ring
    have h2 : tetDet3 z₁ z₂ q z₂ = 0 := by rw [tetDet3_expand]; ring
    rw [h1, h2]
    ring
  have hy_lin (q : EuclideanSpace ℝ (Fin 3)) :
      tetDet3 z₁ z₂ q (β₁ • y₁ + β₂ • y₂ + β₃ • y₃) =
        β₁ * tetDet3 z₁ z₂ q y₁ + β₂ * tetDet3 z₁ z₂ q y₂ + β₃ * tetDet3 z₁ z₂ q y₃ := by
    have haff := tetDet3_affine_last (Finset.univ : Finset (Fin 3)) z₁ z₂ q
      ![y₁, y₂, y₃] ![β₁, β₂, β₃] (by simpa [Fin.sum_univ_three] using hsum)
    simpa [Fin.sum_univ_three] using haff
  have e1 : β₂ * c₃ = β₃ * c₂ := by
    have h0 := hp_van y₁
    rw [heqy, hy_lin] at h0
    have hself : tetDet3 z₁ z₂ y₁ y₁ = 0 := (tetDet3_self_zero z₁ z₂ y₁).2.2
    have hflip : tetDet3 z₁ z₂ y₁ y₃ = -c₂ := by simp only [c₂, tetDet3_expand]; ring
    rw [hself, hflip] at h0
    change β₁ * 0 + β₂ * c₃ + β₃ * -c₂ = 0 at h0
    linarith
  have e2 : β₃ * c₁ = β₁ * c₃ := by
    have h0 := hp_van y₂
    rw [heqy, hy_lin] at h0
    have hself : tetDet3 z₁ z₂ y₂ y₂ = 0 := (tetDet3_self_zero z₁ z₂ y₂).2.2
    have hflip : tetDet3 z₁ z₂ y₂ y₁ = -c₃ := by simp only [c₃, tetDet3_expand]; ring
    rw [hself, hflip] at h0
    change β₁ * -c₃ + β₂ * 0 + β₃ * c₁ = 0 at h0
    linarith
  have e3 : β₁ * c₂ = β₂ * c₁ := by
    have h0 := hp_van y₃
    rw [heqy, hy_lin] at h0
    have hself : tetDet3 z₁ z₂ y₃ y₃ = 0 := (tetDet3_self_zero z₁ z₂ y₃).2.2
    have hflip : tetDet3 z₁ z₂ y₃ y₂ = -c₁ := by simp only [c₁, tetDet3_expand]; ring
    rw [hself, hflip] at h0
    change β₁ * c₂ + β₂ * -c₁ + β₃ * 0 = 0 at h0
    linarith
  set S : ℝ := c₁ + c₂ + c₃
  have hS_eq : S = tetDet3 y₁ y₂ y₃ z₂ - tetDet3 y₁ y₂ y₃ z₁ :=
    fivePoint_scalar_id z₁ z₂ y₁ y₂ y₃
  have hS_ne : S ≠ 0 := by
    rw [hS_eq]
    intro h0
    have heq : tetDet3 y₁ y₂ y₃ z₂ = tetDet3 y₁ y₂ y₃ z₁ := sub_eq_zero.mp h0
    rw [heq] at h
    nlinarith [sq_nonneg (tetDet3 y₁ y₂ y₃ z₁)]
  have hS1 : S * β₁ = c₁ := by
    calc S * β₁ = β₁ * c₁ + β₁ * c₂ + β₁ * c₃ := by dsimp [S]; ring
      _ = β₁ * c₁ + β₂ * c₁ + β₃ * c₁ := by linarith [e2, e3]
      _ = (β₁ + β₂ + β₃) * c₁ := by ring
      _ = c₁ := by rw [hsum, one_mul]
  have hS2 : S * β₂ = c₂ := by
    calc S * β₂ = β₂ * c₁ + β₂ * c₂ + β₂ * c₃ := by dsimp [S]; ring
      _ = β₁ * c₂ + β₂ * c₂ + β₃ * c₂ := by linarith [e1, e3]
      _ = (β₁ + β₂ + β₃) * c₂ := by ring
      _ = c₂ := by rw [hsum, one_mul]
  have hS3 : S * β₃ = c₃ := by
    calc S * β₃ = β₃ * c₁ + β₃ * c₂ + β₃ * c₃ := by dsimp [S]; ring
      _ = β₁ * c₃ + β₂ * c₃ + β₃ * c₃ := by linarith [e1, e2]
      _ = (β₁ + β₂ + β₃) * c₃ := by ring
      _ = c₃ := by rw [hsum, one_mul]
  have hb₁_pos : 0 < β₁ := lt_of_le_of_ne hb₁ fun h0 ↦ hc1 (by rw [← hS1, ← h0, mul_zero])
  have hb₂_pos : 0 < β₂ := lt_of_le_of_ne hb₂ fun h0 ↦ hc2 (by rw [← hS2, ← h0, mul_zero])
  have hb₃_pos : 0 < β₃ := lt_of_le_of_ne hb₃ fun h0 ↦ hc3 (by rw [← hS3, ← h0, mul_zero])
  rcases hS_ne.lt_or_gt with hSn | hSp
  · exact hnotsame (Or.inr ⟨by rw [← hS1]; exact mul_neg_of_neg_of_pos hSn hb₁_pos,
      by rw [← hS2]; exact mul_neg_of_neg_of_pos hSn hb₂_pos,
      by rw [← hS3]; exact mul_neg_of_neg_of_pos hSn hb₃_pos⟩)
  · exact hnotsame (Or.inl ⟨by rw [← hS1]; exact mul_pos hSp hb₁_pos,
      by rw [← hS2]; exact mul_pos hSp hb₂_pos,
      by rw [← hS3]; exact mul_pos hSp hb₃_pos⟩)

private lemma image_simplexSet_pair_eq {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f)
    {a b : ι} (hmem : ({a, b} : Finset ι) ∈ K) :
    f '' K.simplexSet {a, b} =
      convexHull ℝ ({f (K.vertex a), f (K.vertex b)} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hfeq := (K.isPolyhedron_iff_eq_polyhedralMap.mp hf).2
  rw [hfeq, K.image_polyhedralMap_simplexSet _ hmem]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    K.polyhedralMap_vertex]

private lemma image_simplexSet_triple_eq {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f)
    {c d e : ι} (hmem : ({c, d, e} : Finset ι) ∈ K) :
    f '' K.simplexSet {c, d, e} =
      convexHull ℝ ({f (K.vertex c), f (K.vertex d), f (K.vertex e)} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  have hfeq := (K.isPolyhedron_iff_eq_polyhedralMap.mp hf).2
  rw [hfeq, K.image_polyhedralMap_simplexSet _ hmem]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    K.polyhedralMap_vertex]

/-- **Lemma 2 ($\alpha$)** (polyhedron-simplex form): for an edge `δ = {a, b} ∈ K` and triangle
`Δ = {c, d, e} ∈ K` of a polyhedron `f`, positive `g(y₁, y₂, y₃, z₁) * g(y₁, y₂, y₃, z₂)` implies
`f(Δ_δ) ∩ f(Δ_Δ) = ∅`. -/
theorem lemma2_alpha_paper {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f)
    {a b c d e : ι} (hδ : ({a, b} : Finset ι) ∈ K) (hΔ : ({c, d, e} : Finset ι) ∈ K)
    (h : 0 < tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex a)) *
      tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex b))) :
    Disjoint (f '' K.simplexSet {a, b}) (f '' K.simplexSet {c, d, e}) := by
  rw [image_simplexSet_pair_eq K hf hδ, image_simplexSet_triple_eq K hf hΔ]
  exact lemma2_alpha h

/-- **Lemma 2 ($\beta$)** (polyhedron-simplex form): under negative `g₁ * g₂` and equal strict
signs of the three cross determinants, `f(Δ_δ) ∩ f(Δ_Δ) ≠ ∅`. -/
theorem lemma2_beta_paper {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f)
    {a b c d e : ι} (hδ : ({a, b} : Finset ι) ∈ K) (hΔ : ({c, d, e} : Finset ι) ∈ K)
    (h : tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex a)) *
      tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex b)) < 0)
    (hsame :
      (0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex d)) (f (K.vertex e)) ∧
       0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex e)) (f (K.vertex c)) ∧
       0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex c)) (f (K.vertex d))) ∨
      (tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex d)) (f (K.vertex e)) < 0 ∧
       tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex e)) (f (K.vertex c)) < 0 ∧
       tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex c)) (f (K.vertex d)) < 0)) :
    (f '' K.simplexSet {a, b} ∩ f '' K.simplexSet {c, d, e}).Nonempty := by
  rw [image_simplexSet_pair_eq K hf hδ, image_simplexSet_triple_eq K hf hΔ]
  exact lemma2_beta h hsame

/-- **Lemma 2 ($\gamma$)** (polyhedron-simplex form): under negative `g₁ * g₂` and nonzero mixed
signs of the three cross determinants, `f(Δ_δ) ∩ f(Δ_Δ) = ∅`. -/
theorem lemma2_gamma_paper {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {f : K.Realization → EuclideanSpace ℝ (Fin 3)} (hf : K.IsPolyhedron f)
    {a b c d e : ι} (hδ : ({a, b} : Finset ι) ∈ K) (hΔ : ({c, d, e} : Finset ι) ∈ K)
    (h : tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex a)) *
      tetDet3 (f (K.vertex c)) (f (K.vertex d)) (f (K.vertex e)) (f (K.vertex b)) < 0)
    (hc1 : tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex d)) (f (K.vertex e)) ≠ 0)
    (hc2 : tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex e)) (f (K.vertex c)) ≠ 0)
    (hc3 : tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex c)) (f (K.vertex d)) ≠ 0)
    (hnotsame : ¬ (
      (0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex d)) (f (K.vertex e)) ∧
       0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex e)) (f (K.vertex c)) ∧
       0 < tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex c)) (f (K.vertex d))) ∨
      (tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex d)) (f (K.vertex e)) < 0 ∧
       tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex e)) (f (K.vertex c)) < 0 ∧
       tetDet3 (f (K.vertex a)) (f (K.vertex b)) (f (K.vertex c)) (f (K.vertex d)) < 0))) :
    Disjoint (f '' K.simplexSet {a, b}) (f '' K.simplexSet {c, d, e}) := by
  rw [image_simplexSet_pair_eq K hf hδ, image_simplexSet_triple_eq K hf hΔ]
  exact lemma2_gamma h hc1 hc2 hc3 hnotsame

/-- Shared-vertex step (`<3>`): when edge `{u, w}` and triangle `{u, y₂, y₃}` meet at `u` and
`tetDet3 (v u) (v y₂) (v y₃) (v w) ≠ 0`, any collision `P_K(v)(p₁) = P_K(v)(p₂)` with
`p₁ ∈ Δ_{u, w}` and `p₂ ∈ Δ_{u, y₂, y₃}` forces `p₁ = p₂` (in fact `p₁ = p₂ = K.vertex u`). -/
theorem shared_vertex_disjoint_of_tetDet3_ne_zero {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι)
    {v : ι → EuclideanSpace ℝ (Fin 3)} {u w y₂ y₃ : ι}
    (hδ : ({u, w} : Finset ι) ∈ K) (hΔ : ({u, y₂, y₃} : Finset ι) ∈ K)
    (haffδ : AffineIndependent ℝ (fun i : ({u, w} : Finset ι) ↦ v i.val))
    (haffΔ : AffineIndependent ℝ (fun i : ({u, y₂, y₃} : Finset ι) ↦ v i.val))
    (hdet : tetDet3 (v u) (v y₂) (v y₃) (v w) ≠ 0) :
    ∀ p₁ ∈ K.simplexSet {u, w}, ∀ p₂ ∈ K.simplexSet {u, y₂, y₃},
      K.polyhedralMap v p₁ = K.polyhedralMap v p₂ → p₁ = p₂ := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hp1_img : K.polyhedralMap v p₁ ∈
      convexHull ℝ ({v u, v w} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hm := Set.mem_image_of_mem (K.polyhedralMap v) hp₁
    rw [K.image_polyhedralMap_simplexSet v hδ] at hm
    simpa [Set.image_insert_eq, Set.image_singleton] using hm
  have hp2_img : K.polyhedralMap v p₂ ∈
      convexHull ℝ ({v u, v y₂, v y₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hm := Set.mem_image_of_mem (K.polyhedralMap v) hp₂
    rw [K.image_polyhedralMap_simplexSet v hΔ] at hm
    simpa [Set.image_insert_eq, Set.image_singleton] using hm
  obtain ⟨t, _, hpt⟩ := (mem_convexHull_two_iff (v u) (v w) _).mp hp1_img
  obtain ⟨β₁, β₂, β₃, _, _, _, hsum, hqb⟩ :=
    (mem_convexHull_three_iff (v u) (v y₂) (v y₃) _).mp hp2_img
  have h1 : tetDet3 (v u) (v y₂) (v y₃) (K.polyhedralMap v p₁) =
      t * tetDet3 (v u) (v y₂) (v y₃) (v w) := by
    rw [hpt, tetDet3_line_last, (tetDet3_self_zero (v u) (v y₂) (v y₃)).1, mul_zero, zero_add]
  have h2 : tetDet3 (v u) (v y₂) (v y₃) (K.polyhedralMap v p₂) = 0 := by
    rw [hqb]
    have haff := tetDet3_affine_last (Finset.univ : Finset (Fin 3)) (v u) (v y₂) (v y₃)
      ![v u, v y₂, v y₃] ![β₁, β₂, β₃] (by simpa [Fin.sum_univ_three] using hsum)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      (tetDet3_self_zero (v u) (v y₂) (v y₃)).1, (tetDet3_self_zero (v u) (v y₂) (v y₃)).2.1,
      (tetDet3_self_zero (v u) (v y₂) (v y₃)).2.2, mul_zero, add_zero] at haff
    simpa [Fin.sum_univ_three] using haff
  have ht0 : t = 0 := by
    rw [heq, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hdet
  have hpu : K.polyhedralMap v p₁ = v u := by
    rw [hpt, ht0, sub_zero, one_smul, zero_smul, add_zero]
  have hp1_supp : (p₁.val.support : Set ι) ⊆ ({u} : Set ι) := by
    simpa only [Finset.coe_singleton] using K.support_subset_of_polyhedralMap_mem_convexHull
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {w})) haffδ hp₁ (by
        rw [hpu]
        exact subset_convexHull ℝ _
          (Set.mem_image_of_mem v (Finset.mem_coe.mpr (Finset.mem_singleton_self u))))
  have hp2_supp : (p₂.val.support : Set ι) ⊆ ({u} : Set ι) := by
    simpa only [Finset.coe_singleton] using K.support_subset_of_polyhedralMap_mem_convexHull
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {y₂, y₃})) haffΔ hp₂ (by
        rw [← heq, hpu]
        exact subset_convexHull ℝ _
          (Set.mem_image_of_mem v (Finset.mem_coe.mpr (Finset.mem_singleton_self u))))
  have hne1 : p₁.val.support.Nonempty := (K.isRelLowerSet_faces (K.support_mem p₁)).1
  have hne2 : p₂.val.support.Nonempty := (K.isRelLowerSet_faces (K.support_mem p₂)).1
  have hs1 : p₁.val.support = {u} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne1, fun x hx ↦ hp1_supp hx⟩
  have hs2 : p₂.val.support = {u} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne2, fun x hx ↦ hp2_supp hx⟩
  exact (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K p₁ hs1).trans
    (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K p₂ hs2).symm

end

end SteffenPolyhedron
