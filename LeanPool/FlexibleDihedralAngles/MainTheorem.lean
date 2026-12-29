/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/MainTheorem.lean`.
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

public import LeanPool.FlexibleDihedralAngles.DihedralVariation
public import LeanPool.FlexibleDihedralAngles.Steffen

/-!
# Main Existence Theorem for Embedded Flexible Polyhedra with Varying Dihedral Angles

Assembly of the geometric, combinatorial, embeddedness, spatial-flexibility, and dihedral-angle
variation results for the $26$-vertex, $72$-edge, $48$-face polyhedron $\mathscr{P}$ in Euclidean
$3$-space $\mathbb{R}^3$, establishing that $\mathscr{P}$ has only triangular faces, has no
self-intersections, is homeomorphic to the unit sphere $\mathbb{S}^2$, and admits a spatial flex
along which none of its $72$ dihedral angles remains constant, under standard Lean axioms.

## Main definitions and results

* `mem_polyPEdges_iff_mem_polyPComplex_card_two`: two-vertex simplices of `polyPComplex` coincide
  with the $72$ edges in `polyPEdges`.
* `thrm1_polyP`: concrete main theorem on `polyPComplex`, `polyPPos`, `flexRadius`, and `polyPFlex`
  establishing pure $2$-dimensional triangular faces, combinatorial $2$-sphere structure, absence of
  self-intersections, homeomorphism to $\mathbb{S}^2$, embeddedness along the entire flex interval
  $[0, \mathrm{flexRadius})$, spatial flexibility, and non-constancy of every edge dihedral angle on
  every initial subinterval $[0, \beta) \subseteq [0, \mathrm{flexRadius})$.
* `thrm1_flexible_polyhedron_all_dihedrals_change`: existential main theorem in Euclidean $3$-space
  $\mathbb{R}^3$ over canonical finite abstract simplicial complexes (`Type 0`).
* `probl1_affirmative`: affirmative resolution of Sabitov's question on the existence of a closed
  self-intersection-free flexible polyhedron in $\mathbb{R}^3$ all of whose dihedral angles change
  during a flex.

## Source correspondence

- `alex_volok_eng.tex` (`arXiv:2406.14147v2`):
  Section 1, Problem 1, Theorem 1, and
  Section 8. The introduction credits O. A. Zaslavsky's 2019 graduate work, reference [14],
  with the earlier construction of the same polyhedron.

## Formalization Notes

None in the statements of Problem 1 or Theorem 1 (note that line 1636 of Section 8 writes
``According to Lemma 3, $\mathscr{P}$ has no self-intersections...'' as a typographical cross-ref
for Lemma 4; both Lemma 3 for $\mathscr{M}$ and Lemma 4 for $\mathscr{P}$ are proved in full).
-/

public section

namespace FlexibleDihedralAngles

/-- A $2$-element vertex subset belongs to `polyPComplex` if and only if it belongs to the $72$-edge
set `polyPEdges`. -/
theorem mem_polyPEdges_iff_mem_polyPComplex_card_two {e : Finset (Fin 26)} :
    e ∈ polyPEdges ↔ e ∈ polyPComplex ∧ e.card = 2 := by
  rw [polyPEdges_def, mem_edgesOfTriangles_iff]
  constructor
  · rintro ⟨hc, t, ht, hsub⟩
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨mem_complexOfTriangles_iff.mpr ⟨⟨a, Finset.mem_insert_self a {b}⟩, t, ht, hsub⟩, hc⟩
  · rintro ⟨hmem, hc⟩
    obtain ⟨_, t, ht, hsub⟩ := mem_complexOfTriangles_iff.mp hmem
    exact ⟨hc, t, ht, hsub⟩

/-- Concrete main theorem for the $26$-vertex, $72$-edge, $48$-face polyhedron $\mathscr{P}$:
1. `polyPComplex` is pure $2$-dimensional (all maximal faces are triangles) and is a combinatorial
   $2$-sphere with $48$ faces and $72$ edges;
2. at `polyPPos`, the geometric realization in $\mathbb{R}^3$ has no self-intersections and is
   homeomorphic to the unit sphere $\mathbb{S}^2 \subseteq \mathbb{R}^3$;
3. `polyPFlex` is a spatial flex of $\mathscr{P}$ on $[0, \mathrm{flexRadius})$ throughout which
   every intermediate polyhedron $\mathscr{P}(t)$ remains free of self-intersections;
4. for every $0 < \beta \le \mathrm{flexRadius}$ and every $2$-vertex edge $e$ of `polyPComplex`,
   the dihedral angle of $\mathscr{P}(t)$ at $e$ is nonconstant on $[0, \beta)$. -/
theorem thrm1_polyP :
    polyPComplex.toPreAbstractSimplicialComplex.IsPure 2 ∧
    polyPComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
    polyPTriangles.card = 48 ∧
    polyPEdges.card = 72 ∧
    HasNoSelfIntersections polyPComplex polyPPos ∧
    Nonempty (polyhedronSet polyPComplex polyPPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsSpatialFlex polyPComplex polyPPos 0 flexRadius polyPFlex ∧
    (∀ t ∈ Set.Ico 0 flexRadius, HasNoSelfIntersections polyPComplex (polyPFlex t)) ∧
    (∀ {β : ℝ}, 0 < β → β ≤ flexRadius →
      ∀ e : Finset (Fin 26), e ∈ polyPComplex → e.card = 2 →
        ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β,
          edgeDihedralAngle polyPComplex (polyPFlex t) e = θ) := by
  refine ⟨isPure_polyPComplex, isCombinatorialSphere_polyPComplex,
    polyPTriangles_card, polyPEdges_card,
    hasNoSelfIntersections_polyP, nonempty_homeomorph_sphere_polyP,
    isSpatialFlex_polyPFlex,
    fun t ht ↦ hasNoSelfIntersections_polyPFlex (by rw [abs_of_nonneg ht.1]; exact ht.2),
    fun hβ_pos hβ_le e he hc ↦ polyP_all_dihedralAngles_change hβ_pos hβ_le
      (mem_polyPEdges_iff_mem_polyPComplex_card_two.mpr ⟨he, hc⟩)⟩

/-- Main existence theorem in Euclidean $3$-space $\mathbb{R}^3$: there exists a finite pure
$2$-dimensional combinatorial $2$-sphere $K$ and a vertex placement
$p_0 : V \to \mathbb{R}^3$ such that the realized polyhedron has only triangular faces, has no
self-intersections, is homeomorphic to the unit sphere $\mathbb{S}^2$, and admits a spatial flex on
$[0, \beta)$ with embedded realizations throughout $[0, \beta)$ along which none of its edge
dihedral angles remains constant. -/
theorem thrm1_flexible_polyhedron_all_dihedrals_change :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V) (p₀ : V → EuclideanSpace ℝ (Fin 3)),
      K.toPreAbstractSimplicialComplex.IsPure 2 ∧
      K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
      HasNoSelfIntersections K p₀ ∧
      Nonempty (polyhedronSet K p₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∃ β > 0, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3),
        IsSpatialFlex K p₀ 0 β P ∧
        (∀ t ∈ Set.Ico 0 β, HasNoSelfIntersections K (P t)) ∧
        (∀ e : Finset V, e ∈ K → e.card = 2 →
          ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, edgeDihedralAngle K (P t) e = θ) := by
  refine ⟨Fin 26, inferInstance, inferInstance, polyPComplex, polyPPos, ?_⟩
  refine ⟨isPure_polyPComplex, isCombinatorialSphere_polyPComplex,
    hasNoSelfIntersections_polyP, nonempty_homeomorph_sphere_polyP,
    flexRadius, flexRadius_pos, polyPFlex, isSpatialFlex_polyPFlex, ?_, ?_⟩
  · exact fun t ht ↦ hasNoSelfIntersections_polyPFlex (by rw [abs_of_nonneg ht.1]; exact ht.2)
  · exact fun e he hc ↦ polyP_all_dihedralAngles_change flexRadius_pos le_rfl
      (mem_polyPEdges_iff_mem_polyPComplex_card_two.mpr ⟨he, hc⟩)

/-- Affirmative answer to Sabitov's question on closed embedded flexible polyhedra in
$\mathbb{R}^3$: there exists a flexible polyhedron without boundary (combinatorial $2$-sphere
homeomorphic to $\mathbb{S}^2$) and without self-intersections in $\mathbb{R}^3$ all of whose
dihedral angles change during a flex. -/
theorem probl1_affirmative :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : AbstractSimplicialComplex V) (p₀ : V → EuclideanSpace ℝ (Fin 3)),
      K.toPreAbstractSimplicialComplex.IsPure 2 ∧
      K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
      HasNoSelfIntersections K p₀ ∧
      Nonempty (polyhedronSet K p₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsFlexiblePolyhedron K p₀ ∧
      ∃ α β : ℝ, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3),
        IsSpatialFlex K p₀ α β P ∧
        (∀ t ∈ Set.Ico α β, HasNoSelfIntersections K (P t)) ∧
        (∀ e : Finset V, e ∈ K → e.card = 2 →
          ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico α β, edgeDihedralAngle K (P t) e = θ) := by
  obtain ⟨V, instF, instD, K, p₀, hpure, hsph, hemb, hhomeo, β, _, P, hflex, hemb_t, hchg⟩ :=
    thrm1_flexible_polyhedron_all_dihedrals_change
  refine ⟨V, instF, instD, K, p₀, ?_⟩
  exact ⟨hpure, hsph, hemb, hhomeo, ⟨0, β, P, hflex⟩, 0, β, P, hflex, hemb_t, hchg⟩

end FlexibleDihedralAngles
