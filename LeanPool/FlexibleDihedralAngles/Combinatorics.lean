/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/Combinatorics.lean`.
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

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Structure and Symmetries of the Polyhedra in Alexandrov--Volokitin

Combinatorial simplicial complexes, dihedral symmetry permutations, combinatorial sphere proofs via
explicit stellar-subdivision sequences, adjacent-face edge pairings, and the edge-type partition for
the Bricard octahedron, modified Steffen polyhedron $\mathscr{M}$, and polyhedron $\mathscr{P}$,
verified under standard Lean axioms.

## Main declarations

- **Symmetry permutations**: `modSteffenLIdx`, `rotKIdx`, `rotLIdx`, `rotKIdx_iterate_four`,
  `rotLIdx_rotKIdx`.
- **Triangle-generated simplicial complexes and stellar moves**: `precomplexOfTriangles`,
  `complexOfTriangles`, `edgesOfTriangles`, `isPure_precomplexOfTriangles`,
  `exists_face_card_three_of_mem_complexOfTriangles`, `precomplexOfTriangles_simplexBoundary`,
  `stellarSubdivision_face_of_triangles`, `isStellarMove_face_of_triangles`,
  `stellarSubdivision_edge_of_triangles`, `isStellarMove_edge_of_triangles`.
- **Octahedron, modified Steffen polyhedron, and polyhedron $\mathscr{P}$**: `octTriangles`,
  `octEdges`, `octComplex`, `octEdgeData`, `exists_two_triangles_of_mem_octEdges`,
  `isCombinatorialSphere_octComplex`, `modSteffenTriangles`, `modSteffenEdges`, `modSteffenComplex`,
  `modSteffenEdgeData`, `exists_two_triangles_of_mem_modSteffenEdges`,
  `isCombinatorialSphere_modSteffenComplex`, `modSteffenTriangles_image_modSteffenLIdx`,
  `map_modSteffenComplex_modSteffenLIdx`, `polyPTriangles`, `polyPEdges`, `polyPComplex`,
  `isCombinatorialSphere_polyPComplex`, `polyPTriangles_image_rotKIdx`,
  `polyPTriangles_image_rotLIdx`, `polyPOrbitFaceReps`, `mem_polyPTriangles_iff_orbit`,
  `polyPEdgeData`, `exists_two_triangles_of_mem_polyPEdges`, `polyPOppVertices`, `bricardEdges`,
  `lemma6Edges`, `lemma7Edges`, `polyPEdges_eq_bricard_union_lemma6_union_lemma7`.

## Source correspondence

- `alex_volok_eng.tex` (`arXiv:2406.14147v2`):
  Section 2, Section 4 & Lemma 2, and
  Section 6, Lemma 4, Tables 3--4.

## Formalization Notes

None.
-/

public section

open Finset

namespace FlexibleDihedralAngles

/-! ### 1. Dihedral and Reflection Permutations -/

section Permutations

/-- Involution on the $9$ vertices of $\mathscr{M}$ induced by $L(x, y, z) = (y, x, -z)$:
$T_1 \leftrightarrow T_4$, $T_2 \leftrightarrow T_3$, $C_2 \leftrightarrow C_2$,
$A_2 \leftrightarrow \overline{B}_1$, $B_1 \leftrightarrow \overline{A}_2$. -/
@[expose] def modSteffenLIdx : Fin 9 ≃ Fin 9 where
  toFun i := match i.1 with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | 6 => 7 | 7 => 6 | 8 => 5 | _ => 0
  invFun i := match i.1 with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 8 | 6 => 7 | 7 => 6 | 8 => 5 | _ => 0
  left_inv := fun i ↦ by revert i; decide
  right_inv := fun i ↦ by revert i; decide
@[simp, grind =] theorem modSteffenLIdx_symm : modSteffenLIdx.symm = modSteffenLIdx := rfl
@[simp, grind =] theorem modSteffenLIdx_apply_self (i : Fin 9) :
    modSteffenLIdx (modSteffenLIdx i) = i := modSteffenLIdx.left_inv i

/-- Order-$4$ permutation on the $26$ vertices of $\mathscr{P}$ induced by the $90^{\circ}$
rotation $K(x, y, z) = (-y, x, z)$ around the $z$-axis. -/
@[expose] def rotKIdx : Fin 26 ≃ Fin 26 where
  toFun i := match i.1 with
    | 0 => 0 | 3 => 3 | 2 => 1 | 1 => 9 | 9 => 15 | 15 => 2
    | 4 => 10 | 10 => 16 | 16 => 21 | 21 => 4 | 5 => 11 | 11 => 17 | 17 => 22 | 22 => 5
    | 6 => 12 | 12 => 18 | 18 => 23 | 23 => 6 | 7 => 13 | 13 => 19 | 19 => 24 | 24 => 7
    | 8 => 14 | 14 => 20 | 20 => 25 | 25 => 8 | _ => 0
  invFun i := match i.1 with
    | 0 => 0 | 3 => 3 | 1 => 2 | 9 => 1 | 15 => 9 | 2 => 15
    | 10 => 4 | 16 => 10 | 21 => 16 | 4 => 21 | 11 => 5 | 17 => 11 | 22 => 17 | 5 => 22
    | 12 => 6 | 18 => 12 | 23 => 18 | 6 => 23 | 13 => 7 | 19 => 13 | 24 => 19 | 7 => 24
    | 14 => 8 | 20 => 14 | 25 => 20 | 8 => 25 | _ => 0
  left_inv := fun i ↦ by revert i; decide
  right_inv := fun i ↦ by revert i; decide
@[simp, grind =] theorem rotKIdx_iterate_four (i : Fin 26) : (rotKIdx^[4]) i = i := by
  revert i; decide
@[simp] theorem rotKIdx_symm_apply (i : Fin 26) : rotKIdx.symm i = (rotKIdx^[3]) i := by
  revert i; decide

/-- Involution on the $26$ vertices of $\mathscr{P}$ induced by $L(x, y, z) = (y, x, -z)$. -/
@[expose] def rotLIdx : Fin 26 ≃ Fin 26 where
  toFun i := match i.1 with
    | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 9 => 15 | 15 => 9 | 4 => 4
    | 10 => 21 | 21 => 10 | 16 => 16 | 5 => 8 | 8 => 5 | 6 => 7 | 7 => 6
    | 11 => 25 | 25 => 11 | 12 => 24 | 24 => 12 | 13 => 23 | 23 => 13
    | 14 => 22 | 22 => 14 | 17 => 20 | 20 => 17 | 18 => 19 | 19 => 18 | _ => 0
  invFun i := match i.1 with
    | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 9 => 15 | 15 => 9 | 4 => 4
    | 10 => 21 | 21 => 10 | 16 => 16 | 5 => 8 | 8 => 5 | 6 => 7 | 7 => 6
    | 11 => 25 | 25 => 11 | 12 => 24 | 24 => 12 | 13 => 23 | 23 => 13
    | 14 => 22 | 22 => 14 | 17 => 20 | 20 => 17 | 18 => 19 | 19 => 18 | _ => 0
  left_inv := fun i ↦ by revert i; decide
  right_inv := fun i ↦ by revert i; decide
@[simp, grind =] theorem rotLIdx_symm : rotLIdx.symm = rotLIdx := rfl
@[simp, grind =] theorem rotLIdx_apply_self (i : Fin 26) : rotLIdx (rotLIdx i) = i :=
  rotLIdx.left_inv i

/-- Dihedral relation $L \circ K = K^{-1} \circ L$ on the $26$ vertices of $\mathscr{P}$. -/
theorem rotLIdx_rotKIdx (i : Fin 26) : rotLIdx (rotKIdx i) = rotKIdx.symm (rotLIdx i) := by
  revert i; decide

/-- Dihedral relation $K \circ L = L \circ K^{-1}$ on the $26$ vertices of $\mathscr{P}$. -/
theorem rotKIdx_rotLIdx (i : Fin 26) : rotKIdx (rotLIdx i) = rotLIdx (rotKIdx.symm i) := by
  revert i; decide

end Permutations

/-! ### 2. Triangle-Generated Complexes and Stellar-Move Bridges -/

section TriangleComplexes

variable {V : Type*}

/-- The pre-abstract simplicial complex generated by a finite family of triangles `tris`. -/
@[expose] def precomplexOfTriangles (tris : Finset (Finset V)) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∃ t ∈ tris, σ ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hσ, t, ht, hσt⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, t, ht, hτσ.trans hσt⟩⟩
theorem precomplexOfTriangles_def (tris : Finset (Finset V)) :
    (precomplexOfTriangles tris).faces = {σ | σ.Nonempty ∧ ∃ t ∈ tris, σ ⊆ t} := rfl
@[simp, grind =] theorem mem_precomplexOfTriangles_iff {tris : Finset (Finset V)}
    {σ : Finset V} : σ ∈ precomplexOfTriangles tris ↔ σ.Nonempty ∧ ∃ t ∈ tris, σ ⊆ t := Iff.rfl

/-- The abstract simplicial complex generated by a finite triangle family `tris` covering `V`. -/
@[expose] def complexOfTriangles (tris : Finset (Finset V))
    (hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t) : AbstractSimplicialComplex V where
  toPreAbstractSimplicialComplex := precomplexOfTriangles tris
  singleton_mem v := let ⟨t, ht, hv⟩ := hcov v
    ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.mpr hv⟩
theorem complexOfTriangles_def (tris : Finset (Finset V)) (hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t) :
    (complexOfTriangles tris hcov).toPreAbstractSimplicialComplex = precomplexOfTriangles tris :=
  rfl
@[simp] theorem complexOfTriangles_toPreAbstractSimplicialComplex (tris : Finset (Finset V))
    (hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t) :
    (complexOfTriangles tris hcov).toPreAbstractSimplicialComplex = precomplexOfTriangles tris :=
  rfl
@[simp, grind =] theorem mem_complexOfTriangles_iff {tris : Finset (Finset V)}
    {hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t} {σ : Finset V} :
    σ ∈ complexOfTriangles tris hcov ↔ σ.Nonempty ∧ ∃ t ∈ tris, σ ⊆ t := Iff.rfl

/-- A complex generated by $3$-element vertex sets is pure of dimension $2$. -/
theorem isPure_precomplexOfTriangles {tris : Finset (Finset V)} (htri : ∀ t ∈ tris, t.card = 3) :
    (precomplexOfTriangles tris).IsPure 2 :=
  PreAbstractSimplicialComplex.isPure_iff.mpr fun _ hσ ↦ by
    obtain ⟨-, t, ht, hσt⟩ := mem_precomplexOfTriangles_iff.mp hσ
    have htc : t.card = 3 := htri t ht
    exact ⟨t, mem_precomplexOfTriangles_iff.mpr
      ⟨Finset.card_pos.mp (by omega), t, ht, Finset.Subset.rfl⟩, hσt, htc⟩

/-- Every face of a triangle-generated complex extends to a $3$-vertex face. -/
theorem exists_face_card_three_of_mem_complexOfTriangles {tris : Finset (Finset V)}
    (htri : ∀ t ∈ tris, t.card = 3) {hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t} {σ : Finset V}
    (hσ : σ ∈ complexOfTriangles tris hcov) :
    ∃ τ ∈ complexOfTriangles tris hcov, τ.card = 3 ∧ σ ⊆ τ := by
  obtain ⟨τ, hτ, hστ, hτc⟩ := (isPure_precomplexOfTriangles htri).exists_coface
    (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hσ)
  exact ⟨τ, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hτ, hτc, hστ⟩

/-- Exact characterization of $3$-element faces of `precomplexOfTriangles`. -/
theorem mem_precomplexOfTriangles_card_three_iff {tris : Finset (Finset V)}
    (htri : ∀ t ∈ tris, t.card = 3) {σ : Finset V} :
    (σ ∈ precomplexOfTriangles tris ∧ σ.card = 3) ↔ σ ∈ tris := by
  constructor
  · intro ⟨⟨_, t, ht, hσt⟩, hσc⟩
    exact Finset.eq_of_subset_of_card_le hσt (by rw [hσc, htri t ht]) ▸ ht
  · intro hσ
    have htc : 0 < σ.card := by have := htri σ hσ; omega
    exact ⟨⟨Finset.card_pos.mp htc, σ, hσ, Finset.Subset.rfl⟩, htri σ hσ⟩

/-- Exact characterization of $3$-element faces of `complexOfTriangles`. -/
theorem mem_complexOfTriangles_card_three_iff {tris : Finset (Finset V)}
    (htri : ∀ t ∈ tris, t.card = 3) {hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t} {σ : Finset V} :
    (σ ∈ complexOfTriangles tris hcov ∧ σ.card = 3) ↔ σ ∈ tris :=
  mem_precomplexOfTriangles_card_three_iff htri

/-- The finite set of $2$-element edges spanned by a triangle family `tris`. -/
@[expose] def edgesOfTriangles [DecidableEq V] (tris : Finset (Finset V)) : Finset (Finset V) :=
  tris.biUnion fun t ↦ t.powersetCard 2
theorem edgesOfTriangles_def [DecidableEq V] (tris : Finset (Finset V)) :
    edgesOfTriangles tris = tris.biUnion fun t ↦ t.powersetCard 2 := rfl
@[simp, grind =] theorem mem_edgesOfTriangles_iff [DecidableEq V] {tris : Finset (Finset V)}
    {e : Finset V} : e ∈ edgesOfTriangles tris ↔ e.card = 2 ∧ ∃ t ∈ tris, e ⊆ t := by
  simp only [edgesOfTriangles, Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨t, ht, het, hec⟩ ↦ ⟨hec, t, ht, het⟩, fun ⟨hec, t, ht, het⟩ ↦ ⟨t, ht, het, hec⟩⟩

/-- Exact characterization of $2$-element faces of `precomplexOfTriangles`. -/
theorem mem_precomplexOfTriangles_card_two_iff [DecidableEq V] {tris : Finset (Finset V)}
    {e : Finset V} : (e ∈ precomplexOfTriangles tris ∧ e.card = 2) ↔ e ∈ edgesOfTriangles tris := by
  rw [mem_precomplexOfTriangles_iff, mem_edgesOfTriangles_iff]
  exact ⟨fun ⟨⟨_, t, ht, het⟩, hec⟩ ↦ ⟨hec, t, ht, het⟩,
    fun ⟨hec, t, ht, het⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), t, ht, het⟩, hec⟩⟩

/-- Exact characterization of $2$-element faces of `complexOfTriangles`. -/
theorem mem_complexOfTriangles_card_two_iff [DecidableEq V] {tris : Finset (Finset V)}
    {hcov : ∀ v : V, ∃ t ∈ tris, v ∈ t} {e : Finset V} :
    (e ∈ complexOfTriangles tris hcov ∧ e.card = 2) ↔ e ∈ edgesOfTriangles tris :=
  mem_precomplexOfTriangles_card_two_iff

/-- Relabeling vertices commutes with `precomplexOfTriangles`. -/
theorem map_precomplexOfTriangles {W : Type*} [DecidableEq W] (tris : Finset (Finset V))
    (f : V → W) :
    (precomplexOfTriangles tris).map f = precomplexOfTriangles (tris.image (Finset.image f)) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_precomplexOfTriangles_iff]
  constructor
  · rintro ⟨σ, ⟨hσne, t, ht, hσt⟩, rfl⟩
    exact ⟨hσne.image f, t.image f, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hσt⟩
  · rintro ⟨hτne, _, htf, hτt⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp htf
    obtain ⟨σ, hσt, rfl⟩ := Finset.subset_image_iff.mp hτt
    exact ⟨σ, ⟨Finset.image_nonempty.mp hτne, t, ht, hσt⟩, rfl⟩

/-- An equivariance on `V` preserving `tris` also preserves `edgesOfTriangles tris`. -/
theorem edgesOfTriangles_image_equiv [DecidableEq V] {T : Finset (Finset V)} (e : V ≃ V)
    (hT : T.image (Finset.image e) = T) :
    (edgesOfTriangles T).image (Finset.image e) = edgesOfTriangles T := by
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_)
    ((Finset.card_image_of_injective _ (Finset.image_injective e.injective)).symm.le)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hpc, t, ht, hpt⟩ := mem_edgesOfTriangles_iff.mp hp
  exact mem_edgesOfTriangles_iff.mpr ⟨by rw [Finset.card_image_of_injective p e.injective, hpc],
    t.image e, hT ▸ Finset.mem_image_of_mem _ ht, Finset.image_subset_image hpt⟩
private lemma ne_of_card_four [DecidableEq V] {a b c d : V}
    (hcard : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hnot (x : V) (s : Finset V) (hs : s.card ≤ 3) (h4 : (insert x s).card = 4) : x ∉ s :=
    fun hm ↦ by rw [Finset.insert_eq_of_mem hm] at h4; omega
  have h1 := hnot a {b, c, d} Finset.card_le_three hcard
  have h2 := hnot b {a, c, d} Finset.card_le_three (by rwa [Finset.insert_comm b a {c, d}])
  have h3 := hnot c {a, b, d} Finset.card_le_three (by
    rw [show insert c ({a, b, d} : Finset V) = {a, b, c, d} from by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact hcard)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2, h3.2.2⟩
private lemma subset_insert_erase_pair [DecidableEq V] {ρ : Finset V} {x y z : V}
    (hsub : ρ ⊆ {x, y, z}) (hx : x ∉ ρ) : ρ ⊆ {y, z} := fun _ hu ↦
  (Finset.mem_insert.mp (hsub hu)).elim (fun h ↦ absurd hu (h ▸ hx)) id
private lemma notMem_precomplex_singleton_of_forall_notMem {T : Finset (Finset V)} {v : V}
    (hv : ∀ t ∈ T, v ∉ t) : ({v} : Finset V) ∉ precomplexOfTriangles T :=
  fun h ↦ let ⟨_, t, ht, hsub⟩ := h; hv t ht (hsub (Finset.mem_singleton_self v))
private lemma drop_from_triple [DecidableEq V] {ρ : Finset V} {x y v : V}
    (hsub : ρ ⊆ {x, y}) (hvx : v ≠ x) (hvy : v ≠ y) :
    ρ ⊆ ({v, x, y} : Finset V).erase v ∧ insert v ρ ⊆ {v, x, y} := by
  have hρ : ρ ⊆ {v, x, y} := fun _ hu ↦ by
    have := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  exact ⟨Finset.subset_erase.mpr ⟨hρ, fun h ↦ (Finset.mem_insert.mp (hsub h)).elim
    hvx (fun h' ↦ hvy (Finset.mem_singleton.mp h'))⟩, Finset.insert_subset (by simp) hρ⟩

/-- The boundary of a $3$-simplex on four distinct vertices `{a, b, c, d}` equals the precomplex
generated by its four triangular faces. -/
theorem precomplexOfTriangles_simplexBoundary [DecidableEq V] {a b c d : V}
    (hcard : ({a, b, c, d} : Finset V).card = 4) :
    PreAbstractSimplicialComplex.simplexBoundary ({a, b, c, d} : Finset V) =
      precomplexOfTriangles ({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset V)) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four hcard
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_simplexBoundary, mem_precomplexOfTriangles_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub ↦ ?_, fun ⟨t, ht, hσt⟩ ↦ ?_⟩
  · obtain ⟨x, hxV, hxσ⟩ := Finset.exists_of_ssubset hsub
    have step : ∀ t ∈ ({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset V)),
        (∀ y ∈ ({a, b, c, d} : Finset V), y ≠ x → y ∈ t) →
        ∃ t' ∈ ({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset V)), σ ⊆ t' :=
      fun t ht h ↦ ⟨t, ht, fun y hy ↦ h y (hsub.subset hy) (fun heq ↦ hxσ (heq ▸ hy))⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxV
    rcases hxV with rfl | rfl | rfl | rfl
    · exact step {b, c, d} (by simp) (by simp_all)
    · exact step {a, c, d} (by simp) (by simp_all)
    · exact step {a, b, d} (by simp) (by simp_all)
    · exact step {a, b, c} (by simp) (by simp_all)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hσt.trans fun y hy ↦ by
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢ <;> tauto, fun heq ↦ ?_⟩
    rcases ht with rfl | rfl | rfl | rfl
    · have : d ∈ ({a, b, c} : Finset V) := hσt (heq ▸ by simp)
      simp [had.symm, hbd.symm, hcd.symm] at this
    · have : c ∈ ({a, b, d} : Finset V) := hσt (heq ▸ by simp)
      simp [hac.symm, hbc.symm, hcd] at this
    · have : b ∈ ({a, c, d} : Finset V) := hσt (heq ▸ by simp)
      simp [hab.symm, hbc, hbd] at this
    · have : a ∈ ({b, c, d} : Finset V) := hσt (heq ▸ by simp)
      simp [hab, hac, had] at this
private lemma precomplex_stellar_iff [DecidableEq V] {T : Finset (Finset V)} {σ : Finset V} {v : V}
    (hσ : σ.Nonempty) (hv : ∀ t ∈ T, v ∉ t) {S E : Finset (Finset V)} (hS : S ⊆ T)
    (h_drop : ∀ {ρ t}, t ∈ S → ρ ⊆ t → ¬ σ ⊆ ρ → ∃ t' ∈ E, ρ ⊆ t'.erase v ∧ insert v ρ ⊆ t')
    (h_back : ∀ {ρ t'}, t' ∈ E → ρ ⊆ t'.erase v → ¬ σ ⊆ ρ ∧ ∃ t ∈ S, ρ ∪ σ ⊆ t)
    (h_other : ∀ t ∈ T, σ ⊆ t → t ∈ S) :
    PreAbstractSimplicialComplex.stellarSubdivision (precomplexOfTriangles T) σ v =
      precomplexOfTriangles ((T \ S) ∪ E) := by
  refine SetLike.ext fun τ ↦ ?_
  by_cases hvτ : v ∈ τ
  · have hτeq : τ = insert v (τ.erase v) := (Finset.insert_erase hvτ).symm
    conv_lhs => rw [hτeq]
    rw [PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff (Finset.notMem_erase v τ),
      mem_precomplexOfTriangles_iff, mem_precomplexOfTriangles_iff]
    refine ⟨fun ⟨hnot, _, t, ht, hsub⟩ ↦ ?_, fun ⟨_, t', ht', hτt'⟩ ↦ ?_⟩
    · obtain ⟨t', ht', -, hτt'⟩ := h_drop (h_other t ht (Finset.subset_union_right.trans hsub))
        (Finset.subset_union_left.trans hsub) hnot
      exact ⟨⟨v, hvτ⟩, t', Finset.mem_union_right _ ht', hτeq ▸ hτt'⟩
    · rcases Finset.mem_union.mp ht' with ht' | ht'
      · exact absurd (hτt' hvτ) (hv t' (Finset.mem_sdiff.mp ht').1)
      · obtain ⟨hnot, t, htS, hun⟩ := h_back ht' (Finset.erase_subset_erase v hτt')
        exact ⟨hnot, hσ.mono Finset.subset_union_right, t, hS htS, hun⟩
  · rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hvτ,
      mem_precomplexOfTriangles_iff, mem_precomplexOfTriangles_iff]
    refine ⟨fun ⟨⟨hτne, t, ht, hτt⟩, hnot⟩ ↦ ⟨hτne, ?_⟩, fun ⟨hτne, t', ht', hτt'⟩ ↦ ?_⟩
    · by_cases htS : t ∈ S
      · obtain ⟨t', ht', hsub, -⟩ := h_drop htS hτt hnot
        exact ⟨t', Finset.mem_union_right _ ht', hsub.trans (Finset.erase_subset v t')⟩
      · exact ⟨t, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, htS⟩), hτt⟩
    · rcases Finset.mem_union.mp ht' with ht' | ht'
      · obtain ⟨ht, htS⟩ := Finset.mem_sdiff.mp ht'
        exact ⟨⟨hτne, t', ht, hτt'⟩, fun hsub ↦ htS (h_other t' ht (hsub.trans hτt'))⟩
      · obtain ⟨hnot, t, htS, hun⟩ := h_back ht' (Finset.subset_erase.mpr ⟨hτt', hvτ⟩)
        exact ⟨⟨hτne, t, hS htS, Finset.subset_union_left.trans hun⟩, hnot⟩
private lemma stellar_back_case [DecidableEq V] {v x y z : V} {σ ρ t : Finset V}
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ σ) (hzx : z ≠ x) (hzy : z ≠ y) (hσt : σ ⊆ t)
    (hsub : ρ ⊆ ({v, x, y} : Finset V).erase v) : ¬ σ ⊆ ρ ∧ ρ ∪ σ ⊆ t := by
  have hxy : ρ ⊆ {x, y} := hsub.trans fun _ hu ↦
    let ⟨h1, h2⟩ := Finset.mem_erase.mp hu; (Finset.mem_insert.mp h2).elim (absurd · h1) id
  exact ⟨fun hs ↦ by have h := hxy (hs hz); simp [hzx, hzy] at h,
    Finset.union_subset (fun _ hu ↦ (Finset.mem_insert.mp (hxy hu)).elim
      (· ▸ hx) (fun h ↦ Finset.mem_singleton.mp h ▸ hy)) hσt⟩

/-- Stellar subdivision of a triangle-generated complex at one of its $3$-element faces. -/
theorem stellarSubdivision_face_of_triangles [DecidableEq V] {T T' : Finset (Finset V)}
    {a b c v : V} (htri : ∀ t ∈ T, t.card = 3) (hmem : ({a, b, c} : Finset V) ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv : ∀ t ∈ T, v ∉ t)
    (hT' : T' = (T.erase {a, b, c}) ∪ {{v, a, b}, {v, b, c}, {v, c, a}}) :
    PreAbstractSimplicialComplex.stellarSubdivision (precomplexOfTriangles T) {a, b, c} v =
      precomplexOfTriangles T' := by
  have hσc : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hva : v ≠ a := fun h ↦ hv _ hmem (h ▸ by simp)
  have hvb : v ≠ b := fun h ↦ hv _ hmem (h ▸ by simp)
  have hvc : v ≠ c := fun h ↦ hv _ hmem (h ▸ by simp)
  rw [hT', ← Finset.sdiff_singleton_eq_erase]
  refine precomplex_stellar_iff ⟨a, by simp⟩ hv (Finset.singleton_subset_iff.mpr hmem) ?_ ?_ ?_
  · intro ρ t ht hρ hnot; rw [Finset.mem_singleton] at ht; subst ht
    obtain ⟨x, hxσ, hxρ⟩ := Finset.not_subset.mp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
    rcases hxσ with rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := drop_from_triple (subset_insert_erase_pair hρ hxρ) hvb hvc
      exact ⟨{v, b, c}, by simp, h1, h2⟩
    · have hρ' : ρ ⊆ {x, c, a} := fun u hu ↦ by
        have := hρ hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      obtain ⟨h1, h2⟩ := drop_from_triple (subset_insert_erase_pair hρ' hxρ) hvc hva
      exact ⟨{v, c, a}, by simp, h1, h2⟩
    · have hρ' : ρ ⊆ {x, a, b} := fun u hu ↦ by
        have := hρ hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      obtain ⟨h1, h2⟩ := drop_from_triple (subset_insert_erase_pair hρ' hxρ) hva hvb
      exact ⟨{v, a, b}, by simp, h1, h2⟩
  · intro ρ t' ht' hρ; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · let h := stellar_back_case (x := a) (y := b) (z := c) (t := {a, b, c})
        (by simp) (by simp) (by simp) hac.symm hbc.symm Subset.rfl hρ
      exact ⟨h.1, {a, b, c}, Finset.mem_singleton_self _, h.2⟩
    · let h := stellar_back_case (x := b) (y := c) (z := a) (t := {a, b, c})
        (by simp) (by simp) (by simp) hab hac Subset.rfl hρ
      exact ⟨h.1, {a, b, c}, Finset.mem_singleton_self _, h.2⟩
    · let h := stellar_back_case (x := c) (y := a) (z := b) (t := {a, b, c})
        (by simp) (by simp) (by simp) hbc hab.symm Subset.rfl hρ
      exact ⟨h.1, {a, b, c}, Finset.mem_singleton_self _, h.2⟩
  · exact fun t ht hsub ↦ Finset.mem_singleton.mpr
      (Finset.eq_of_subset_of_card_le hsub (by rw [hσc, htri t ht])).symm

/-- Starring a $3$-element triangle of `T` at a fresh vertex `v` is a stellar move between
triangle-generated precomplexes. -/
theorem isStellarMove_face_of_triangles [DecidableEq V] {T T' : Finset (Finset V)} {a b c v : V}
    (htri : ∀ t ∈ T, t.card = 3) (hmem : ({a, b, c} : Finset V) ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv : ∀ t ∈ T, v ∉ t)
    (hT' : T' = (T.erase {a, b, c}) ∪ {{v, a, b}, {v, b, c}, {v, c, a}}) :
    PreAbstractSimplicialComplex.IsStellarMove
      (precomplexOfTriangles T) (precomplexOfTriangles T') :=
  PreAbstractSimplicialComplex.isStellarMove_iff.mpr
    ⟨{a, b, c}, v, mem_precomplexOfTriangles_iff.mpr ⟨⟨a, by simp⟩, {a, b, c}, hmem, Subset.rfl⟩,
      notMem_precomplex_singleton_of_forall_notMem hv,
      (stellarSubdivision_face_of_triangles htri hmem hab hac hbc hv hT').symm⟩

/-- Stellar subdivision of a triangle-generated complex along an interior edge `{a, b}` shared by
two triangles `{a, b, c}` and `{a, b, d}`. -/
theorem stellarSubdivision_edge_of_triangles [DecidableEq V] {T T' : Finset (Finset V)}
    {a b c d v : V} (hmem1 : ({a, b, c} : Finset V) ∈ T) (hmem2 : ({a, b, d} : Finset V) ∈ T)
    (hcard : ({a, b, c, d} : Finset V).card = 4)
    (hedge : ∀ t ∈ T, {a, b} ⊆ t → t = {a, b, c} ∨ t = {a, b, d}) (hv : ∀ t ∈ T, v ∉ t)
    (hT' : T' = ((T.erase {a, b, c}).erase {a, b, d}) ∪
      {{v, a, c}, {v, b, c}, {v, a, d}, {v, b, d}}) :
    PreAbstractSimplicialComplex.stellarSubdivision (precomplexOfTriangles T) {a, b} v =
      precomplexOfTriangles T' := by
  obtain ⟨hab, hac, had, hbc, hbd, -⟩ := ne_of_card_four hcard
  have hva : v ≠ a := fun h ↦ hv _ hmem1 (h ▸ by simp)
  have hvb : v ≠ b := fun h ↦ hv _ hmem1 (h ▸ by simp)
  have hvc : v ≠ c := fun h ↦ hv _ hmem1 (h ▸ by simp)
  have hvd : v ≠ d := fun h ↦ hv _ hmem2 (h ▸ by simp)
  have hsdiff : ((T.erase {a, b, c}).erase {a, b, d}) = T \ {{a, b, c}, {a, b, d}} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      not_or]; tauto
  rw [hT', hsdiff]
  refine precomplex_stellar_iff ⟨a, by simp⟩ hv (fun t ht ↦ (Finset.mem_insert.mp ht).elim
    (· ▸ hmem1) (fun h ↦ Finset.mem_singleton.mp h ▸ hmem2)) ?_ ?_ fun t ht hsub ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hedge t ht hsub
  · intro ρ t ht hρ hnot
    have hsplit : a ∉ ρ ∨ b ∉ ρ := not_and_or.mp fun ⟨ha, hb⟩ ↦
      hnot (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    have hhalf : ∀ {z : V}, ρ ⊆ {a, b, z} → v ≠ z →
        ∃ t' ∈ ({{v, a, z}, {v, b, z}} : Finset (Finset V)), ρ ⊆ t'.erase v ∧ insert v ρ ⊆ t' := by
      intro z hρz hvz; rcases hsplit with ha | hb
      · obtain ⟨h1, h2⟩ := drop_from_triple (subset_insert_erase_pair hρz ha) hvb hvz
        exact ⟨{v, b, z}, by simp, h1, h2⟩
      · have hρ' : ρ ⊆ {b, a, z} := fun u hu ↦ by
          have := hρz hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        obtain ⟨h1, h2⟩ := drop_from_triple (subset_insert_erase_pair hρ' hb) hva hvz
        exact ⟨{v, a, z}, by simp, h1, h2⟩
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · obtain ⟨t', ht', h1, h2⟩ := hhalf hρ hvc
      refine ⟨t', ?_, h1, h2⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ht' ⊢; tauto
    · rw [Finset.mem_singleton.mp ht'] at hρ
      obtain ⟨t', ht', h1, h2⟩ := hhalf hρ hvd
      refine ⟨t', ?_, h1, h2⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ht' ⊢; tauto
  · intro ρ t' ht' hρ
    have hsubc : ({a, b} : Finset V) ⊆ {a, b, c} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hsubd : ({a, b} : Finset V) ⊆ {a, b, d} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · let h := stellar_back_case (x := a) (y := c) (z := b) (t := {a, b, c})
        (by simp) (by simp) (by simp) hab.symm hbc hsubc hρ
      exact ⟨h.1, {a, b, c}, by simp, h.2⟩
    · let h := stellar_back_case (x := b) (y := c) (z := a) (t := {a, b, c})
        (by simp) (by simp) (by simp) hab hac hsubc hρ
      exact ⟨h.1, {a, b, c}, by simp, h.2⟩
    · let h := stellar_back_case (x := a) (y := d) (z := b) (t := {a, b, d})
        (by simp) (by simp) (by simp) hab.symm hbd hsubd hρ
      exact ⟨h.1, {a, b, d}, by simp, h.2⟩
    · let h := stellar_back_case (x := b) (y := d) (z := a) (t := {a, b, d})
        (by simp) (by simp) (by simp) hab had hsubd hρ
      exact ⟨h.1, {a, b, d}, by simp, h.2⟩

/-- Starring an interior edge `{a, b}` shared by exactly two triangles `{a, b, c}` and `{a, b, d}`
of `T` at a fresh vertex `v` is a stellar move between triangle-generated precomplexes. -/
theorem isStellarMove_edge_of_triangles [DecidableEq V] {T T' : Finset (Finset V)} {a b c d v : V}
    (hmem1 : ({a, b, c} : Finset V) ∈ T) (hmem2 : ({a, b, d} : Finset V) ∈ T)
    (hcard : ({a, b, c, d} : Finset V).card = 4)
    (hedge : ∀ t ∈ T, {a, b} ⊆ t → t = {a, b, c} ∨ t = {a, b, d}) (hv : ∀ t ∈ T, v ∉ t)
    (hT' : T' = ((T.erase {a, b, c}).erase {a, b, d}) ∪
      {{v, a, c}, {v, b, c}, {v, a, d}, {v, b, d}}) :
    PreAbstractSimplicialComplex.IsStellarMove
      (precomplexOfTriangles T) (precomplexOfTriangles T') :=
  PreAbstractSimplicialComplex.isStellarMove_iff.mpr
    ⟨{a, b}, v, mem_precomplexOfTriangles_iff.mpr ⟨⟨a, by simp⟩, {a, b, c}, hmem1, by simp⟩,
      notMem_precomplex_singleton_of_forall_notMem hv,
      (stellarSubdivision_edge_of_triangles hmem1 hmem2 hcard hedge hv hT').symm⟩

end TriangleComplexes

/-! ### 3. Sorted List Bridges, Edge-Data Pairings, and Stellar Chains -/

section StellarChains
private def triSet {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}
private def listToTris {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (L.map triSet).toFinset
private def pairSet {n : ℕ} (p : Fin n × Fin n) : Finset (Fin n) := {p.1, p.2}
private def listToEdges {n : ℕ} (E : List (Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (E.map pairSet).toFinset
private inductive StellarStep (n : ℕ) where | face (a b c v : Fin n) | edge (a b c d v : Fin n)
private def sortTri {n : ℕ} (a b c : Fin n) : Fin n × Fin n × Fin n :=
  if a ≤ b then (if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b))
  else (if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a))
private lemma triSet_sortTri {n : ℕ} (a b c : Fin n) : triSet (sortTri a b c) = {a, b, c} := by
  dsimp only [sortTri, triSet]; split_ifs <;> ext x <;> simp [or_comm, or_left_comm]
private def sortPair {n : ℕ} (a b : Fin n) : Fin n × Fin n := if a ≤ b then (a, b) else (b, a)
private lemma pairSet_sortPair {n : ℕ} (a b : Fin n) : pairSet (sortPair a b) = {a, b} := by
  dsimp only [sortPair, pairSet]; split_ifs <;> ext x <;> simp [or_comm]
private def triHas {n : ℕ} (t : Fin n × Fin n × Fin n) (x : Fin n) : Bool :=
  x == t.1 || x == t.2.1 || x == t.2.2
private lemma mem_triSet_iff_triHas {n : ℕ} {t : Fin n × Fin n × Fin n} {x : Fin n} :
    x ∈ triSet t ↔ triHas t x = true := by simp [triSet, triHas, or_assoc]
private def listAllPairsNe {α : Type*} [BEq α] : List α → Bool
  | [] => true | x :: xs => xs.all (fun y ↦ !(x == y)) && listAllPairsNe xs
private lemma nodup_of_listAllPairsNe {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, listAllPairsNe xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listAllPairsNe, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ by simpa using h.1 x hx, nodup_of_listAllPairsNe h.2⟩
private lemma sorted_triSet_inj {n : ℕ} {t₁ t₂ : Fin n × Fin n × Fin n}
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h2 : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : triSet t₁ = triSet t₂) : t₁ = t₂ := by
  have hm : ∀ x, x ∈ triSet t₁ ↔ x ∈ triSet t₂ := fun x ↦ by rw [heq]
  simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hm
  have a1 := (hm t₁.1).mp (Or.inl rfl); have b1 := (hm t₁.2.1).mp (Or.inr (Or.inl rfl))
  have c1 := (hm t₁.2.2).mp (Or.inr (Or.inr rfl)); have a2 := (hm t₂.1).mpr (Or.inl rfl)
  have b2 := (hm t₂.2.1).mpr (Or.inr (Or.inl rfl)); have c2 := (hm t₂.2.2).mpr (Or.inr (Or.inr rfl))
  rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
  simp only [Prod.mk.injEq] at *; exact ⟨by omega, by omega, by omega⟩
private lemma sorted_pairSet_inj {n : ℕ} {p₁ p₂ : Fin n × Fin n}
    (h1 : p₁.1 < p₁.2) (h2 : p₂.1 < p₂.2) (heq : pairSet p₁ = pairSet p₂) : p₁ = p₂ := by
  have hm : ∀ x, x ∈ pairSet p₁ ↔ x ∈ pairSet p₂ := fun x ↦ by rw [heq]
  simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hm
  have a1 := (hm p₁.1).mp (Or.inl rfl); have b1 := (hm p₁.2).mp (Or.inr rfl)
  have a2 := (hm p₂.1).mpr (Or.inl rfl); have b2 := (hm p₂.2).mpr (Or.inr rfl)
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  simp only [Prod.mk.injEq] at *; exact ⟨by omega, by omega⟩
private lemma card_listToTris_of_bool {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (hsort : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true)
    (hnodup : listAllPairsNe L = true) : (listToTris L).card = L.length := by
  have hs := fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp hsort t ht)
  rw [listToTris, List.toFinset_card_of_nodup, List.length_map]
  exact (nodup_of_listAllPairsNe hnodup).map_on fun t₁ ht₁ t₂ ht₂ h ↦
    sorted_triSet_inj (hs t₁ ht₁) (hs t₂ ht₂) h
private lemma card_eq_three_of_sortedTris {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    (hsort : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true)
    {t : Finset (Fin n)} (ht : t ∈ listToTris L) : t.card = 3 := by
  obtain ⟨s, hsL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨h12, h23⟩ := of_decide_eq_true (List.all_eq_true.mp hsort s hsL)
  rw [triSet, Finset.card_insert_of_notMem (by simp [h12.ne, (h12.trans h23).ne]),
    Finset.card_insert_of_notMem (by simp [h23.ne]), Finset.card_singleton]
private lemma card_listToEdges_of_bool {n : ℕ} {E : List (Fin n × Fin n)}
    (hsort : E.all (fun p ↦ decide (p.1 < p.2)) = true)
    (hnodup : listAllPairsNe E = true) : (listToEdges E).card = E.length := by
  have hs := fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp hsort p hp)
  rw [listToEdges, List.toFinset_card_of_nodup, List.length_map]
  exact (nodup_of_listAllPairsNe hnodup).map_on fun p₁ hp₁ p₂ hp₂ h ↦
    sorted_pairSet_inj (hs p₁ hp₁) (hs p₂ hp₂) h
private lemma pair_subset_triple_cases {n : ℕ} {e : Finset (Fin n)} {a b c : Fin n}
    (he : e.card = 2) (hsub : e ⊆ {a, b, c}) : e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  by_cases ha : a ∈ e
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha, he])
    have hy_mem : y ∈ e.erase a := hy ▸ Finset.mem_singleton_self y
    have hsub2 : e = {a, y} := by rw [← Finset.insert_erase ha, hy]
    rcases Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hy_mem).2) with rfl | hy'
    · exact absurd rfl (Finset.mem_erase.mp hy_mem).1
    · rcases Finset.mem_insert.mp hy' with rfl | hy''
      · exact Or.inl hsub2
      · rw [Finset.mem_singleton.mp hy''] at hsub2; exact Or.inr (Or.inl hsub2)
  · right; right; exact Finset.eq_of_subset_of_card_le (subset_insert_erase_pair hsub ha)
      (by have := Finset.card_le_two (a := b) (b := c); omega)
private lemma edgesOfTriangles_eq_listToEdges {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    {E : List (Fin n × Fin n)} (hE : E.all (fun p ↦ decide (p.1 < p.2)) = true)
    (hLE : L.all (fun t ↦
      E.contains (t.1, t.2.1) && E.contains (t.1, t.2.2) && E.contains (t.2.1, t.2.2)) = true)
    (hEL : E.all (fun p ↦ L.any (fun t ↦ triHas t p.1 && triHas t p.2)) = true) :
    edgesOfTriangles (listToTris L) = listToEdges E := by
  ext e; rw [mem_edgesOfTriangles_iff, listToEdges, List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨hec, t, ht, het⟩
    obtain ⟨s, hsL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    have hs := List.all_eq_true.mp hLE s hsL
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
    rcases pair_subset_triple_cases hec het with rfl | rfl | rfl
    · exact ⟨(s.1, s.2.1), hs.1.1, rfl⟩
    · exact ⟨(s.1, s.2.2), hs.1.2, rfl⟩
    · exact ⟨(s.2.1, s.2.2), hs.2, rfl⟩
  · rintro ⟨p, hpE, rfl⟩
    have hp := of_decide_eq_true (List.all_eq_true.mp hE p hpE)
    obtain ⟨s, hsL, hst⟩ := List.any_eq_true.mp (List.all_eq_true.mp hEL p hpE)
    simp only [Bool.and_eq_true] at hst
    refine ⟨Finset.card_pair hp.ne, triSet s,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hsL, rfl⟩), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_triSet_iff_triHas.mpr hst.1
    · rw [Finset.mem_singleton.mp hx']; exact mem_triSet_iff_triHas.mpr hst.2
private lemma listToTris_image_equiv {n : ℕ} {L : List (Fin n × Fin n × Fin n)} (e : Fin n ≃ Fin n)
    (hL : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true)
    (himg : L.all (fun t ↦ L.any (fun s ↦
      triHas s (e t.1) && triHas s (e t.2.1) && triHas s (e t.2.2))) = true) :
    (listToTris L).image (Finset.image e) = listToTris L := by
  refine Finset.eq_of_subset_of_card_le (fun t' ht' ↦ ?_)
    ((Finset.card_image_of_injective _ (Finset.image_injective e.injective)).symm.le)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
  obtain ⟨u, huL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨s, hsL, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp himg u huL)
  simp only [Bool.and_eq_true] at hs
  have hsub : (triSet u).image e ⊆ triSet s := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_triSet_iff_triHas.mpr (by tauto)
  have h1c : ((triSet u).image e).card = 3 := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact card_eq_three_of_sortedTris hL (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, huL, rfl⟩))
  have h2c : (triSet s).card = 3 :=
    card_eq_three_of_sortedTris hL (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hsL, rfl⟩))
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)) ▸
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hsL, rfl⟩)
private lemma cover_of_sortedTris {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (h : (List.finRange n).all (fun v ↦ L.any (fun t ↦ triHas t v)) = true) :
    ∀ v : Fin n, ∃ t ∈ listToTris L, v ∈ t := fun v ↦
  let ⟨t, htL, htv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v))
  ⟨triSet t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩), mem_triSet_iff_triHas.mpr htv⟩
private def edgeDataValid {n : ℕ} (T : List (Fin n × Fin n × Fin n))
    (E : List (Fin n × Fin n)) (D : List (Fin n × Fin n × Fin n × Fin n)) : Bool :=
  D.all fun p ↦ decide (p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
      p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2) &&
    E.contains (p.1, p.2.1) && T.contains (sortTri p.1 p.2.1 p.2.2.1) &&
    T.contains (sortTri p.1 p.2.1 p.2.2.2) &&
    T.all fun t ↦ !triHas t p.1 || !triHas t p.2.1 ||
      (t == sortTri p.1 p.2.1 p.2.2.1 || t == sortTri p.1 p.2.1 p.2.2.2)
private lemma edge_uniq_of_triHas {n : ℕ} {T : List (Fin n × Fin n × Fin n)} {a b c d : Fin n}
    (huniq : ∀ s ∈ T, (triHas s a = false ∨ triHas s b = false) ∨
      s = sortTri a b c ∨ s = sortTri a b d)
    {t : Finset (Fin n)} (ht : t ∈ listToTris T) (hsub : ({a, b} : Finset (Fin n)) ⊆ t) :
    t = {a, b, c} ∨ t = {a, b, d} := by
  obtain ⟨s, hsT, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  have ha := mem_triSet_iff_triHas.mp (hsub (Finset.mem_insert_self a {b}))
  have hb := mem_triSet_iff_triHas.mp
    (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  rcases huniq s hsT with (hna | hnb) | (h1 | h2)
  · rw [ha] at hna; cases hna
  · rw [hb] at hnb; cases hnb
  · exact Or.inl (h1 ▸ triSet_sortTri a b c)
  · exact Or.inr (h2 ▸ triSet_sortTri a b d)
private lemma edgeData_spec_aux {n : ℕ} {T : List (Fin n × Fin n × Fin n)}
    {E : List (Fin n × Fin n)} {D : List (Fin n × Fin n × Fin n × Fin n)}
    {Tset Eset : Finset (Finset (Fin n))} (hT : Tset = listToTris T) (hE : Eset = listToEdges E)
    (hchk : edgeDataValid T E D = true) {a b c d : Fin n} (h : (a, b, c, d) ∈ D) :
    a < b ∧ c < d ∧ ({a, b, c, d} : Finset (Fin n)).card = 4 ∧
      ({a, b} : Finset (Fin n)) ∈ Eset ∧ ({a, b, c} : Finset (Fin n)) ∈ Tset ∧
      ({a, b, d} : Finset (Fin n)) ∈ Tset ∧
      ∀ t ∈ Tset, ({a, b} : Finset (Fin n)) ⊆ t → t = {a, b, c} ∨ t = {a, b, d} := by
  subst hT; subst hE
  have hc := List.all_eq_true.mp hchk (a, b, c, d) h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hab, hcd, hac, had, hbc, hbd⟩, hedge⟩, ht1⟩, ht2⟩, huniq⟩
  have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd.ne]), Finset.card_singleton]
  exact ⟨hab, hcd, hcard, List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hedge, rfl⟩),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨sortTri a b c, ht1, triSet_sortTri a b c⟩),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨sortTri a b d, ht2, triSet_sortTri a b d⟩),
    fun _ ht hsub ↦ edge_uniq_of_triHas huniq ht hsub⟩
private lemma exists_edgeData_aux {n : ℕ} {E : List (Fin n × Fin n)}
    {D : List (Fin n × Fin n × Fin n × Fin n)} {Eset : Finset (Finset (Fin n))}
    (hE : Eset = listToEdges E)
    (hcov : E.all (fun e ↦ D.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true)
    {e : Finset (Fin n)} (he : e ∈ Eset) :
    ∃ a b c d : Fin n, (a, b, c, d) ∈ D ∧ e = {a, b} := by
  subst hE
  obtain ⟨p, hpE, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  obtain ⟨⟨a, b, c, d⟩, hpD, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov p hpE)
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨a, b, c, d, hpD, by rw [pairSet, hb.1, hb.2]⟩
private lemma insert_pair_comm {n : ℕ} (x y z : Fin n) :
    ({x, y, z} : Finset (Fin n)) = insert z {x, y} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
private lemma exists_two_triangles_aux {n : ℕ} {T : List (Fin n × Fin n × Fin n)}
    {E : List (Fin n × Fin n)} {D : List (Fin n × Fin n × Fin n × Fin n)}
    {Tset Eset : Finset (Finset (Fin n))} (hT : Tset = listToTris T) (hE : Eset = listToEdges E)
    (hchk : edgeDataValid T E D = true)
    (hcov : E.all (fun e ↦ D.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true)
    {e : Finset (Fin n)} (he : e ∈ Eset) :
    ∃ c d : Fin n, c ≠ d ∧ c ∉ e ∧ d ∉ e ∧ insert c e ∈ Tset ∧
      insert d e ∈ Tset ∧ ∀ t ∈ Tset, e ⊆ t → t = insert c e ∨ t = insert d e := by
  obtain ⟨a, b, c, d, hp, rfl⟩ := exists_edgeData_aux hE hcov he
  obtain ⟨-, hcd, hcard, -, ht1, ht2, huniq⟩ := edgeData_spec_aux hT hE hchk hp
  obtain ⟨_, hac, had, hbc, hbd, _⟩ := ne_of_card_four hcard
  refine ⟨c, d, hcd.ne, by simp [hac.symm, hbc.symm], by simp [had.symm, hbd.symm],
    (insert_pair_comm a b c).symm ▸ ht1, (insert_pair_comm a b d).symm ▸ ht2,
    fun t ht hsub ↦ ?_⟩
  rw [← insert_pair_comm a b c, ← insert_pair_comm a b d]; exact huniq t ht hsub

/-- Opposite-vertex lookup helper on an `EdgeData` pairing table. -/
@[expose] def findOpp {n : ℕ} (D : List (Fin n × Fin n × Fin n × Fin n)) (u v : Fin n) :
    Fin n × Fin n :=
  match D.find? (fun p ↦ (min u v == p.1) && (max u v == p.2.1)) with
  | some p => (p.2.2.1, p.2.2.2) | none => (u, v)
private lemma oppVertices_spec_aux {n : ℕ} {T : List (Fin n × Fin n × Fin n)}
    {E : List (Fin n × Fin n)} {D : List (Fin n × Fin n × Fin n × Fin n)}
    {Tset Eset : Finset (Finset (Fin n))} (hT : Tset = listToTris T) (hE : Eset = listToEdges E)
    (hchk : edgeDataValid T E D = true)
    (hcov : E.all (fun e ↦ D.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true)
    {u v : Fin n} (huv : ({u, v} : Finset (Fin n)) ∈ Eset) :
    (findOpp D u v).1 < (findOpp D u v).2 ∧ (findOpp D u v).1 ∉ ({u, v} : Finset (Fin n)) ∧
      (findOpp D u v).2 ∉ ({u, v} : Finset (Fin n)) ∧
      ({u, v, (findOpp D u v).1} : Finset (Fin n)) ∈ Tset ∧
      ({u, v, (findOpp D u v).2} : Finset (Fin n)) ∈ Tset ∧
      ∀ t ∈ Tset, ({u, v} : Finset (Fin n)) ⊆ t →
        t = {u, v, (findOpp D u v).1} ∨ t = {u, v, (findOpp D u v).2} := by
  dsimp only [findOpp]
  cases h : D.find? (fun p ↦ (min u v == p.1) && (max u v == p.2.1)) with
  | none =>
    obtain ⟨a, b, c, d, hp, heq⟩ := exists_edgeData_aux hE hcov huv
    obtain ⟨hab, -⟩ := edgeData_spec_aux hT hE hchk hp
    have hm : ∀ x ∈ ({u, v} : Finset (Fin n)), x = a ∨ x = b := fun x hx ↦ by
      rw [heq] at hx; simpa using hx
    have hne : u ≠ v := fun h ↦ by
      have hc := congrArg Finset.card heq; simp [h, Finset.card_pair hab.ne] at hc
    have hnone := List.find?_eq_none.mp h (a, b, c, d) hp
    rcases hm u (by simp) with rfl | rfl <;> rcases hm v (by simp) with rfl | rfl <;>
      simp_all [min_eq_left hab.le, max_eq_right hab.le, min_eq_right hab.le, max_eq_left hab.le]
  | some p =>
    rcases p with ⟨a, b, c, d⟩
    have hsome := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hsome
    obtain ⟨-, hcd, hcard, -, ht1, ht2, huniq⟩ :=
      edgeData_spec_aux hT hE hchk (List.mem_of_find?_eq_some h)
    have hbeq : ({u, v} : Finset (Fin n)) = {a, b} := by
      rcases le_total u v with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hsome; rw [hsome.1, hsome.2]
      · rw [min_eq_right hle, max_eq_left hle] at hsome; rw [hsome.1, hsome.2, Finset.pair_comm]
    obtain ⟨_, hac, had, hbc, hbd, _⟩ := ne_of_card_four hcard
    have h3 : ∀ z : Fin n, ({u, v, z} : Finset (Fin n)) = {a, b, z} := fun z ↦ by
      rw [insert_pair_comm, hbeq, ← insert_pair_comm]
    refine ⟨hcd, hbeq ▸ by simp [hac.symm, hbc.symm], hbeq ▸ by simp [had.symm, hbd.symm],
      (h3 c).symm ▸ ht1, (h3 d).symm ▸ ht2, fun t ht hsub ↦ ?_⟩
    rw [h3 c, h3 d]; exact huniq t ht (hbeq ▸ hsub)
private def stepValid {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : StellarStep n → Bool
  | .face a b c v =>
    (a != b && a != c && b != c) && L.contains (sortTri a b c) && L.all (fun t ↦ !triHas t v)
  | .edge a b c d v =>
    (a != b && a != c && a != d && b != c && b != d && c != d) &&
    L.contains (sortTri a b c) && L.contains (sortTri a b d) && L.all (fun t ↦ !triHas t v) &&
    L.all (fun t ↦ !triHas t a || !triHas t b || (t == sortTri a b c || t == sortTri a b d))
private def applyStep {n : ℕ} (L : List (Fin n × Fin n × Fin n)) :
    StellarStep n → List (Fin n × Fin n × Fin n)
  | .face a b c v =>
    sortTri v a b :: sortTri v b c :: sortTri v c a :: L.filter (fun t ↦ !(t == sortTri a b c))
  | .edge a b c d v => sortTri v a c :: sortTri v b c :: sortTri v a d :: sortTri v b d ::
    L.filter (fun t ↦ !(t == sortTri a b c) && !(t == sortTri a b d))
private def sameTris {n : ℕ} (L₁ L₂ : List (Fin n × Fin n × Fin n)) : Bool :=
  L₁.all (fun t ↦ L₂.contains t) && L₂.all (fun t ↦ L₁.contains t)
private lemma listToTris_eq_of_sameTris {n : ℕ} {L₁ L₂ : List (Fin n × Fin n × Fin n)}
    (h : sameTris L₁ L₂ = true) : listToTris L₁ = listToTris L₂ := by
  simp only [sameTris, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at h
  ext τ; simp only [listToTris, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨t, ht, e⟩ ↦ ⟨t, h.1 t ht, e⟩, fun ⟨t, ht, e⟩ ↦ ⟨t, h.2 t ht, e⟩⟩
private lemma sortTri_sorted {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sortTri a b c).1 < (sortTri a b c).2.1 ∧ (sortTri a b c).2.1 < (sortTri a b c).2.2 := by
  dsimp only [sortTri]; split_ifs <;> dsimp only <;> refine ⟨?_, ?_⟩ <;> omega
private lemma isStellarMove_of_stepValid {n : ℕ} {L : List (Fin n × Fin n × Fin n)}
    {step : StellarStep n} (hL : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true)
    (h : stepValid L step = true) :
    PreAbstractSimplicialComplex.IsStellarMove
      (precomplexOfTriangles (listToTris L))
      (precomplexOfTriangles (listToTris (applyStep L step))) := by
  have hs := fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp hL t ht)
  have htri_inj : ∀ s ∈ L, ∀ {a b c : Fin n},
      a ≠ b → a ≠ c → b ≠ c → (triSet s = {a, b, c} ↔ s = sortTri a b c) := fun s hsL a b c
        hab hac hbc ↦ ⟨fun heq ↦ sorted_triSet_inj (hs s hsL) (sortTri_sorted hab hac hbc)
      (heq.trans (triSet_sortTri a b c).symm), (· ▸ triSet_sortTri a b c)⟩
  have hv_fresh : ∀ {v : Fin n}, (∀ t ∈ L, triHas t v = false) →
      ∀ t ∈ listToTris L, v ∉ t := fun hv t ht hvt ↦ by
    obtain ⟨s, hsL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    have hnot := hv s hsL; rw [mem_triSet_iff_triHas.mp hvt] at hnot; cases hnot
  cases step with
  | face a b c v =>
    simp only [stepValid, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨hab, hac⟩, hbc⟩, hmem⟩, hv⟩
    have hTeq : listToTris (applyStep L (.face a b c v)) =
        ((listToTris L).erase {a, b, c}) ∪ {{v, a, b}, {v, b, c}, {v, c, a}} := by
      ext t; simp only [applyStep, listToTris, List.map_cons, List.toFinset_cons, triSet_sortTri,
        Finset.mem_insert, Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_map,
        List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | ⟨s, ⟨hsL, hne⟩, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl ⟨fun he ↦ hne ((htri_inj s hsL hab hac hbc).mp he), s, hsL, rfl⟩
      · rintro (⟨hne, s, hsL, rfl⟩ | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr
            ⟨s, ⟨hsL, fun he ↦ hne ((htri_inj s hsL hab hac hbc).mpr he)⟩, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    exact isStellarMove_face_of_triangles (fun _ ht ↦ card_eq_three_of_sortedTris hL ht)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sortTri a b c, hmem, triSet_sortTri a b c⟩))
      hab hac hbc (hv_fresh hv) hTeq
  | edge a b c d v =>
    simp only [stepValid, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hm1⟩, hm2⟩, hv⟩, hedge⟩
    have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    have hTeq : listToTris (applyStep L (.edge a b c d v)) =
        (((listToTris L).erase {a, b, c}).erase {a, b, d}) ∪
          {{v, a, c}, {v, b, c}, {v, a, d}, {v, b, d}} := by
      ext t; simp only [applyStep, listToTris, List.map_cons, List.toFinset_cons, triSet_sortTri,
        Finset.mem_insert, Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_map,
        List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | ⟨s, ⟨hsL, hne1, hne2⟩, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inl ⟨fun he ↦ hne2 ((htri_inj s hsL hab had hbd).mp he),
            fun he ↦ hne1 ((htri_inj s hsL hab hac hbc).mp he), s, hsL, rfl⟩
      · rintro (⟨hne2, hne1, s, hsL, rfl⟩ | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, ⟨hsL,
            fun he ↦ hne1 ((htri_inj s hsL hab hac hbc).mpr he),
            fun he ↦ hne2 ((htri_inj s hsL hab had hbd).mpr he)⟩, rfl⟩)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    exact isStellarMove_edge_of_triangles
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sortTri a b c, hm1, triSet_sortTri a b c⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨sortTri a b d, hm2, triSet_sortTri a b d⟩))
      hcard (fun _ ht hsub ↦ edge_uniq_of_triHas hedge ht hsub) (hv_fresh hv) hTeq
private def runChainValid {n : ℕ} (L₀ : List (Fin n × Fin n × Fin n))
    (steps : List (StellarStep n)) (L₁ : List (Fin n × Fin n × Fin n)) : Bool :=
  L₀.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) && match steps with
  | [] => sameTris L₀ L₁ | s :: rest => stepValid L₀ s && runChainValid (applyStep L₀ s) rest L₁
private lemma stellarEquivalent_of_runChainValid {n : ℕ}
    {L₀ L₁ : List (Fin n × Fin n × Fin n)} {steps : List (StellarStep n)}
    (h : runChainValid L₀ steps L₁ = true) :
    PreAbstractSimplicialComplex.StellarEquivalent
      (precomplexOfTriangles (listToTris L₀)) (precomplexOfTriangles (listToTris L₁)) := by
  induction steps generalizing L₀ with
  | nil => simp only [runChainValid, Bool.and_eq_true] at h; rw [listToTris_eq_of_sameTris h.2]
  | cons s rest ih =>
    simp only [runChainValid, Bool.and_eq_true] at h
    exact (isStellarMove_of_stepValid h.1 h.2.1).stellarEquivalent.trans (ih h.2.2)
private lemma isCombinatorialSphere_of_runChainValid {n : ℕ}
    {L₀ L₁ : List (Fin n × Fin n × Fin n)} {steps : List (StellarStep n)}
    {a b c d : Fin n} (hcard : ({a, b, c, d} : Finset (Fin n)).card = 4)
    (hL₀ : L₀ = [sortTri a b c, sortTri a b d, sortTri a c d, sortTri b c d])
    (hchain : runChainValid L₀ steps L₁ = true) :
    (precomplexOfTriangles (listToTris L₁)).IsCombinatorialSphere 2 := by
  have hbdry : precomplexOfTriangles (listToTris L₀) =
      PreAbstractSimplicialComplex.simplexBoundary ({a, b, c, d} : Finset (Fin n)) := by
    rw [precomplexOfTriangles_simplexBoundary hcard, hL₀]; congr 1
    simp [listToTris, triSet_sortTri]
  have hse := (stellarEquivalent_of_runChainValid hchain).symm; rw [hbdry] at hse
  exact PreAbstractSimplicialComplex.isCombinatorialSphere_iff.mpr
    ⟨{a, b, c, d}, hcard, hse.stellarEquivalentUpToRelabeling⟩
private lemma fin4_to_0123 (k : Fin 4) : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by
  fin_cases k <;> simp
private lemma fin4_mem_0123 {k : ℕ} (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) : k < 4 := by
  rcases hk with rfl | rfl | rfl | rfl <;> omega
private lemma image_pair_sortPair {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :
    pairSet (sortPair (f x) (f y)) = (pairSet (x, y)).image f := by
  rw [pairSet_sortPair]; simp [pairSet, Finset.image_insert, Finset.image_singleton]
private lemma image_tri_sortTri {n : ℕ} (f : Fin n → Fin n) (x y z : Fin n) :
    triSet (sortTri (f x) (f y) (f z)) = (triSet (x, y, z)).image f := by
  rw [triSet_sortTri]; simp [triSet, Finset.image_insert, Finset.image_singleton]
private lemma biUnion_rotK_eq_listToEdges {n : ℕ} (g : Fin n ≃ Fin n) (ps : List (Fin n × Fin n)) :
    ((listToEdges ps).biUnion fun e ↦
      (Finset.univ : Finset (Fin 4)).image fun k ↦ e.image (g^[k.1])) =
    listToEdges (ps.flatMap fun p ↦ [0, 1, 2, 3].map fun k ↦ sortPair (g^[k] p.1) (g^[k] p.2)) := by
  ext e; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, listToEdges,
    List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, k, rfl⟩
    exact ⟨_, ⟨p, hp, k.1, fin4_to_0123 k, rfl⟩, image_pair_sortPair (g^[k.1]) p.1 p.2⟩
  · rintro ⟨_, ⟨p, hp, k, hk, rfl⟩, rfl⟩
    exact ⟨pairSet p, ⟨p, hp, rfl⟩, ⟨k, fin4_mem_0123 hk⟩,
      (image_pair_sortPair (g^[k]) p.1 p.2).symm⟩
private lemma biUnion_dihedral_eq_gen {α : Type*} {n : ℕ} (toSet : α → Finset (Fin n))
    (lift : (Fin n → Fin n) → α → α) (hlift : ∀ f x, toSet (lift f x) = (toSet x).image f)
    (g h : Fin n ≃ Fin n) (xs : List α) :
    (((xs.map toSet).toFinset).biUnion fun s ↦ (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      {s.image (g^[k.1]), (s.image (g^[k.1])).image h}) =
    ((xs.flatMap fun x ↦ [0, 1, 2, 3].flatMap fun k ↦
      [lift (g^[k]) x, lift (h ∘ g^[k]) x]).map toSet).toFinset := by
  ext s; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, k, rfl | rfl⟩
    · exact ⟨_, ⟨x, hx, k.1, fin4_to_0123 k, Or.inl rfl⟩, hlift (g^[k.1]) x⟩
    · exact ⟨_, ⟨x, hx, k.1, fin4_to_0123 k, Or.inr rfl⟩, by
        simpa [Finset.image_image] using hlift (h ∘ g^[k.1]) x⟩
  · rintro ⟨_, ⟨x, hx, k, hk, rfl | rfl⟩, rfl⟩
    · exact ⟨toSet x, ⟨x, hx, rfl⟩, ⟨k, fin4_mem_0123 hk⟩, Or.inl (hlift (g^[k]) x)⟩
    · exact ⟨toSet x, ⟨x, hx, rfl⟩, ⟨k, fin4_mem_0123 hk⟩, Or.inr (by
        simpa [Finset.image_image] using hlift (h ∘ g^[k]) x)⟩
private lemma biUnion_dihedral_eq_listToEdges {n : ℕ} (g h : Fin n ≃ Fin n)
    (ps : List (Fin n × Fin n)) :
    ((listToEdges ps).biUnion fun e ↦ (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      {e.image (g^[k.1]), (e.image (g^[k.1])).image h}) =
    listToEdges (ps.flatMap fun p ↦ [0, 1, 2, 3].flatMap fun k ↦
      [sortPair (g^[k] p.1) (g^[k] p.2), sortPair (h (g^[k] p.1)) (h (g^[k] p.2))]) :=
  biUnion_dihedral_eq_gen pairSet (fun f p ↦ sortPair (f p.1) (f p.2))
    (fun f p ↦ image_pair_sortPair f p.1 p.2) g h ps
private lemma biUnion_dihedral_eq_listToTris {n : ℕ} (g h : Fin n ≃ Fin n)
    (rs : List (Fin n × Fin n × Fin n)) :
    ((listToTris rs).biUnion fun r ↦ (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      {r.image (g^[k.1]), (r.image (g^[k.1])).image h}) =
    listToTris (rs.flatMap fun r ↦ [0, 1, 2, 3].flatMap fun k ↦
      [ sortTri (g^[k] r.1) (g^[k] r.2.1) (g^[k] r.2.2),
        sortTri (h (g^[k] r.1)) (h (g^[k] r.2.1)) (h (g^[k] r.2.2)) ]) :=
  biUnion_dihedral_eq_gen triSet (fun f r ↦ sortTri (f r.1) (f r.2.1) (f r.2.2))
    (fun f r ↦ image_tri_sortTri f r.1 r.2.1 r.2.2) g h rs

end StellarChains

/-! ### 4. Concrete Polyhedra: Octahedron, Modified Steffen $\mathscr{M}$, and $\mathscr{P}$ -/

section Octahedron
private def octTriList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,2,4), (1,2,4), (1,3,4), (0,3,4), (0,2,5), (1,2,5), (1,3,5), (0,3,5)]

/-- List of all $12$ edges `(a, b)` of the octahedron together with their two opposite vertices
`(c, d)` forming the two adjacent faces `{a, b, c}` and `{a, b, d}` (`a < b`, `c < d`). -/
@[expose] def octEdgeData : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [ (0,2,4,5), (0,3,4,5), (0,4,2,3), (0,5,2,3), (1,2,4,5), (1,3,4,5),
    (1,4,2,3), (1,5,2,3), (2,4,0,1), (2,5,0,1), (3,4,0,1), (3,5,0,1) ]
private def octEdgeList : List (Fin 6 × Fin 6) := octEdgeData.map fun p ↦ (p.1, p.2.1)

/-- The $8$ triangular faces of the octahedron on `Fin 6`
(`0 = A₁, 1 = A₂, 2 = B₁, 3 = B₂, 4 = C₁, 5 = C₂`). -/
@[expose] def octTriangles : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {2, 1, 4}, {1, 3, 4}, {3, 0, 4}, {0, 2, 5}, {2, 1, 5}, {1, 3, 5}, {3, 0, 5}}
/-- The $12$ edges of the octahedron on `Fin 6`. -/
@[expose] def octEdges : Finset (Finset (Fin 6)) := edgesOfTriangles octTriangles
private lemma octTriangles_eq_listToTris : octTriangles = listToTris octTriList := by
  simp [octTriangles, listToTris, octTriList, triSet, Finset.insert_comm (2 : Fin 6) 1,
    Finset.insert_comm (3 : Fin 6) 0]
private lemma octEdges_eq_listToEdges : octEdges = listToEdges octEdgeList := by
  rw [octEdges, octTriangles_eq_listToTris]
  exact edgesOfTriangles_eq_listToEdges (by decide) (by decide) (by decide)

/-- Every vertex of `Fin 6` belongs to a face of `octTriangles`. -/
theorem octTriangles_cov (v : Fin 6) : ∃ t ∈ octTriangles, v ∈ t :=
  octTriangles_eq_listToTris ▸ cover_of_sortedTris octTriList (by decide) v

/-- The abstract simplicial complex of the octahedron on `Fin 6`. -/
@[expose] def octComplex : AbstractSimplicialComplex (Fin 6) :=
  complexOfTriangles octTriangles octTriangles_cov
theorem octTriangles_def : octTriangles =
    {{0, 2, 4}, {2, 1, 4}, {1, 3, 4}, {3, 0, 4}, {0, 2, 5}, {2, 1, 5}, {1, 3, 5}, {3, 0, 5}} := rfl
theorem octEdges_def : octEdges = edgesOfTriangles octTriangles := rfl
@[simp] theorem octComplex_toPreAbstractSimplicialComplex :
    octComplex.toPreAbstractSimplicialComplex = precomplexOfTriangles octTriangles := rfl

/-- The octahedron has $8$ triangular faces. -/
theorem octTriangles_card : octTriangles.card = 8 := by
  rw [octTriangles_eq_listToTris]; exact card_listToTris_of_bool (by decide) (by decide)

/-- The octahedron has $12$ edges. -/
theorem octEdges_card : octEdges.card = 12 := by
  rw [octEdges_eq_listToEdges]; exact card_listToEdges_of_bool (by decide) (by decide)

/-- Every face of `octTriangles` has $3$ vertices. -/
theorem card_eq_three_of_mem_octTriangles {t : Finset (Fin 6)} (ht : t ∈ octTriangles) :
    t.card = 3 := card_eq_three_of_sortedTris (by decide) (octTriangles_eq_listToTris ▸ ht)

/-- Every edge of `octEdges` has $2$ vertices. -/
theorem card_eq_two_of_mem_octEdges {e : Finset (Fin 6)} (he : e ∈ octEdges) : e.card = 2 :=
  (mem_edgesOfTriangles_iff.mp he).1

/-- The octahedron is pure $2$-dimensional. -/
theorem isPure_octComplex : octComplex.toPreAbstractSimplicialComplex.IsPure 2 :=
  isPure_precomplexOfTriangles (fun _ ht ↦ card_eq_three_of_mem_octTriangles ht)

/-- The octahedron is a combinatorial $2$-sphere (via $2$ stellar moves from
$\partial \Delta^3$). -/
theorem isCombinatorialSphere_octComplex :
    octComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 := by
  rw [octComplex_toPreAbstractSimplicialComplex, octTriangles_eq_listToTris]
  let L₀ := [sortTri (0 : Fin 6) 1 4, sortTri 0 1 5, sortTri 0 4 5, sortTri 1 4 5]
  exact isCombinatorialSphere_of_runChainValid (a := 0) (b := 1) (c := 4) (d := 5) (by decide) rfl
    (by decide : runChainValid L₀ [.edge 0 1 4 5 2, .edge 4 5 0 1 3] octTriList = true)
private lemma octEdgeData_check :
    edgeDataValid octTriList octEdgeList octEdgeData = true := by decide
private lemma octEdges_covered_by_edgeData :
    octEdgeList.all (fun e ↦ octEdgeData.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true := by
  decide

/-- Every tuple `(a, b, c, d)` in `octEdgeData` gives the two adjacent faces `{a, b, c}` and
`{a, b, d}` of `{a, b}` in `octTriangles`. -/
theorem octEdgeData_spec {a b c d : Fin 6} (h : (a, b, c, d) ∈ octEdgeData) :
    a < b ∧ c < d ∧ ({a, b, c, d} : Finset (Fin 6)).card = 4 ∧
      ({a, b} : Finset (Fin 6)) ∈ octEdges ∧ ({a, b, c} : Finset (Fin 6)) ∈ octTriangles ∧
      ({a, b, d} : Finset (Fin 6)) ∈ octTriangles ∧
      ∀ t ∈ octTriangles, ({a, b} : Finset (Fin 6)) ⊆ t → t = {a, b, c} ∨ t = {a, b, d} :=
  edgeData_spec_aux octTriangles_eq_listToTris octEdges_eq_listToEdges octEdgeData_check h

/-- Every edge `e ∈ octEdges` corresponds to a tuple in `octEdgeData`. -/
theorem exists_mem_octEdgeData_of_mem_octEdges {e : Finset (Fin 6)} (he : e ∈ octEdges) :
    ∃ a b c d : Fin 6, (a, b, c, d) ∈ octEdgeData ∧ e = {a, b} :=
  exists_edgeData_aux octEdges_eq_listToEdges octEdges_covered_by_edgeData he

/-- Every edge `e ∈ octEdges` belongs to exactly two triangles of `octTriangles`. -/
theorem exists_two_triangles_of_mem_octEdges {e : Finset (Fin 6)} (he : e ∈ octEdges) :
    ∃ c d : Fin 6, c ≠ d ∧ c ∉ e ∧ d ∉ e ∧ insert c e ∈ octTriangles ∧
      insert d e ∈ octTriangles ∧ ∀ t ∈ octTriangles, e ⊆ t → t = insert c e ∨ t = insert d e :=
  exists_two_triangles_aux octTriangles_eq_listToTris octEdges_eq_listToEdges
    octEdgeData_check octEdges_covered_by_edgeData he

end Octahedron

section ModifiedSteffen
private def modSteffenTriList : List (Fin 9 × Fin 9 × Fin 9) :=
  [ (0,1,5), (0,2,6), (0,5,6), (1,3,7), (1,4,5), (1,4,7), (2,3,8),
    (2,4,6), (2,4,8), (3,7,8), (4,5,6), (4,7,8), (0,1,3), (0,2,3) ]

/-- List of all $21$ edges `(a, b)` of $\mathscr{M}$ together with their two opposite vertices
`(c, d)` forming the two adjacent faces `{a, b, c}` and `{a, b, d}` (`a < b`, `c < d`). -/
@[expose] def modSteffenEdgeData : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [ (0,1,3,5), (0,2,3,6), (0,3,1,2), (0,5,1,6), (0,6,2,5), (1,3,0,7), (1,4,5,7),
    (1,5,0,4), (1,7,3,4), (2,3,0,8), (2,4,6,8), (2,6,0,4), (2,8,3,4), (3,7,1,8),
    (3,8,2,7), (4,5,1,6), (4,6,2,5), (4,7,1,8), (4,8,2,7), (5,6,0,4), (7,8,3,4) ]
private def modSteffenEdgeList : List (Fin 9 × Fin 9) :=
  modSteffenEdgeData.map fun p ↦ (p.1, p.2.1)

/-- The $14$ triangular faces of the modified Steffen polyhedron $\mathscr{M}$ on `Fin 9`
(`0 = T₁, 1 = T₂, 2 = T₃, 3 = T₄, 4 = C₂, 5 = A₂, 6 = B₁, 7 = Ā₂, 8 = B̄₁`). -/
@[expose] def modSteffenTriangles : Finset (Finset (Fin 9)) :=
  { {0,1,5}, {0,2,6}, {0,5,6}, {1,3,7}, {1,4,5}, {1,4,7}, {2,3,8},
    {2,4,6}, {2,4,8}, {3,7,8}, {4,5,6}, {4,7,8}, {0,1,3}, {0,2,3} }
/-- The $21$ edges of the modified Steffen polyhedron $\mathscr{M}$ on `Fin 9`. -/
@[expose] def modSteffenEdges : Finset (Finset (Fin 9)) := edgesOfTriangles modSteffenTriangles
private lemma modSteffenTriangles_eq_listToTris :
    modSteffenTriangles = listToTris modSteffenTriList := by
  simp [modSteffenTriangles, listToTris, modSteffenTriList, triSet]
private lemma modSteffenEdges_eq_listToEdges :
    modSteffenEdges = listToEdges modSteffenEdgeList := by
  rw [modSteffenEdges, modSteffenTriangles_eq_listToTris]
  exact edgesOfTriangles_eq_listToEdges (by decide) (by decide) (by decide)

/-- Every vertex of `Fin 9` belongs to a face of `modSteffenTriangles`. -/
theorem modSteffenTriangles_cov (v : Fin 9) : ∃ t ∈ modSteffenTriangles, v ∈ t :=
  modSteffenTriangles_eq_listToTris ▸ cover_of_sortedTris modSteffenTriList (by decide) v

/-- The abstract simplicial complex of the modified Steffen polyhedron $\mathscr{M}$ on `Fin 9`. -/
@[expose] def modSteffenComplex : AbstractSimplicialComplex (Fin 9) :=
  complexOfTriangles modSteffenTriangles modSteffenTriangles_cov
theorem modSteffenTriangles_def : modSteffenTriangles =
    { {0,1,5}, {0,2,6}, {0,5,6}, {1,3,7}, {1,4,5}, {1,4,7}, {2,3,8},
      {2,4,6}, {2,4,8}, {3,7,8}, {4,5,6}, {4,7,8}, {0,1,3}, {0,2,3} } := rfl
theorem modSteffenEdges_def : modSteffenEdges = edgesOfTriangles modSteffenTriangles := rfl
@[simp] theorem modSteffenComplex_toPreAbstractSimplicialComplex :
    modSteffenComplex.toPreAbstractSimplicialComplex = precomplexOfTriangles modSteffenTriangles :=
  rfl

/-- The modified Steffen polyhedron $\mathscr{M}$ has $14$ triangular faces. -/
theorem modSteffenTriangles_card : modSteffenTriangles.card = 14 := by
  rw [modSteffenTriangles_eq_listToTris]; exact card_listToTris_of_bool (by decide) (by decide)

/-- The modified Steffen polyhedron $\mathscr{M}$ has $21$ edges. -/
theorem modSteffenEdges_card : modSteffenEdges.card = 21 := by
  rw [modSteffenEdges_eq_listToEdges]; exact card_listToEdges_of_bool (by decide) (by decide)

/-- Every face of `modSteffenTriangles` has $3$ vertices. -/
theorem card_eq_three_of_mem_modSteffenTriangles {t : Finset (Fin 9)}
    (ht : t ∈ modSteffenTriangles) : t.card = 3 :=
  card_eq_three_of_sortedTris (by decide) (modSteffenTriangles_eq_listToTris ▸ ht)

/-- Every edge of `modSteffenEdges` has $2$ vertices. -/
theorem card_eq_two_of_mem_modSteffenEdges {e : Finset (Fin 9)} (he : e ∈ modSteffenEdges) :
    e.card = 2 := (mem_edgesOfTriangles_iff.mp he).1

/-- The modified Steffen polyhedron $\mathscr{M}$ is pure $2$-dimensional. -/
theorem isPure_modSteffenComplex : modSteffenComplex.toPreAbstractSimplicialComplex.IsPure 2 :=
  isPure_precomplexOfTriangles (fun _ ht ↦ card_eq_three_of_mem_modSteffenTriangles ht)

/-- The permutation `modSteffenLIdx` preserves the triangle set of $\mathscr{M}$. -/
@[simp] theorem modSteffenTriangles_image_modSteffenLIdx :
    modSteffenTriangles.image (Finset.image modSteffenLIdx) = modSteffenTriangles := by
  rw [modSteffenTriangles_eq_listToTris]
  exact listToTris_image_equiv modSteffenLIdx (by decide) (by decide)

/-- The permutation `modSteffenLIdx` preserves the edge set of $\mathscr{M}$. -/
@[simp] theorem modSteffenEdges_image_modSteffenLIdx :
    modSteffenEdges.image (Finset.image modSteffenLIdx) = modSteffenEdges :=
  edgesOfTriangles_image_equiv modSteffenLIdx modSteffenTriangles_image_modSteffenLIdx

/-- Membership in `modSteffenTriangles` is invariant under `modSteffenLIdx`. -/
theorem mem_modSteffenTriangles_image_modSteffenLIdx {t : Finset (Fin 9)}
    (ht : t ∈ modSteffenTriangles) : t.image modSteffenLIdx ∈ modSteffenTriangles :=
  modSteffenTriangles_image_modSteffenLIdx ▸ Finset.mem_image_of_mem _ ht

/-- The simplicial complex `modSteffenComplex` is invariant under `modSteffenLIdx`. -/
theorem map_modSteffenComplex_modSteffenLIdx :
    modSteffenComplex.toPreAbstractSimplicialComplex.map modSteffenLIdx =
      modSteffenComplex.toPreAbstractSimplicialComplex := by
  rw [modSteffenComplex_toPreAbstractSimplicialComplex, map_precomplexOfTriangles,
    modSteffenTriangles_image_modSteffenLIdx]

/-- The modified Steffen polyhedron $\mathscr{M}$ is a combinatorial $2$-sphere (via $5$ stellar
moves from $\partial \Delta^3$). -/
theorem isCombinatorialSphere_modSteffenComplex :
    modSteffenComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 := by
  rw [modSteffenComplex_toPreAbstractSimplicialComplex, modSteffenTriangles_eq_listToTris]
  let L₀ := [sortTri (2 : Fin 9) 4 7, sortTri 2 4 8, sortTri 2 7 8, sortTri 4 7 8]
  let steps : List (StellarStep 9) :=
    [.face 2 7 8 3, .edge 2 7 3 4 1, .edge 1 2 3 4 0, .face 0 2 4 6, .edge 0 4 1 6 5]
  exact isCombinatorialSphere_of_runChainValid (a := 2) (b := 4) (c := 7) (d := 8)
    (by decide) rfl (by decide : runChainValid L₀ steps modSteffenTriList = true)
private lemma modSteffenEdgeData_check :
    edgeDataValid modSteffenTriList modSteffenEdgeList modSteffenEdgeData = true := by decide
private lemma modSteffenEdges_covered_by_edgeData :
    modSteffenEdgeList.all
      (fun e ↦ modSteffenEdgeData.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true := by decide

/-- Every tuple `(a, b, c, d)` in `modSteffenEdgeData` gives the two adjacent faces `{a, b, c}`
and `{a, b, d}` of `{a, b}` in `modSteffenTriangles`. -/
theorem modSteffenEdgeData_spec {a b c d : Fin 9} (h : (a, b, c, d) ∈ modSteffenEdgeData) :
    a < b ∧ c < d ∧ ({a, b, c, d} : Finset (Fin 9)).card = 4 ∧
      ({a, b} : Finset (Fin 9)) ∈ modSteffenEdges ∧
      ({a, b, c} : Finset (Fin 9)) ∈ modSteffenTriangles ∧
      ({a, b, d} : Finset (Fin 9)) ∈ modSteffenTriangles ∧
      ∀ t ∈ modSteffenTriangles, ({a, b} : Finset (Fin 9)) ⊆ t →
        t = {a, b, c} ∨ t = {a, b, d} :=
  edgeData_spec_aux modSteffenTriangles_eq_listToTris modSteffenEdges_eq_listToEdges
    modSteffenEdgeData_check h

/-- Every edge `e ∈ modSteffenEdges` corresponds to a tuple in `modSteffenEdgeData`. -/
theorem exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges {e : Finset (Fin 9)}
    (he : e ∈ modSteffenEdges) :
    ∃ a b c d : Fin 9, (a, b, c, d) ∈ modSteffenEdgeData ∧ e = {a, b} :=
  exists_edgeData_aux modSteffenEdges_eq_listToEdges modSteffenEdges_covered_by_edgeData he

/-- Every edge `e ∈ modSteffenEdges` belongs to exactly two triangles of `modSteffenTriangles`. -/
theorem exists_two_triangles_of_mem_modSteffenEdges {e : Finset (Fin 9)}
    (he : e ∈ modSteffenEdges) :
    ∃ c d : Fin 9, c ≠ d ∧ c ∉ e ∧ d ∉ e ∧ insert c e ∈ modSteffenTriangles ∧
      insert d e ∈ modSteffenTriangles ∧
      ∀ t ∈ modSteffenTriangles, e ⊆ t → t = insert c e ∨ t = insert d e :=
  exists_two_triangles_aux modSteffenTriangles_eq_listToTris modSteffenEdges_eq_listToEdges
    modSteffenEdgeData_check modSteffenEdges_covered_by_edgeData he

end ModifiedSteffen

section PolyhedronP
private def polyPTriList : List (Fin 26 × Fin 26 × Fin 26) :=
  [ (0,1,5), (0,2,6), (0,5,6), (1,3,7), (1,4,5), (1,4,7), (2,3,8), (2,4,6), (2,4,8), (3,7,8),
    (4,5,6), (4,7,8), (0,9,11), (0,1,12), (0,11,12), (3,9,13), (9,10,11), (9,10,13), (1,3,14),
    (1,10,12), (1,10,14), (3,13,14), (10,11,12), (10,13,14), (0,15,17), (0,9,18), (0,17,18),
    (3,15,19), (15,16,17), (15,16,19), (3,9,20), (9,16,18), (9,16,20), (3,19,20), (16,17,18),
    (16,19,20), (0,2,22), (0,15,23), (0,22,23), (2,3,24), (2,21,22), (2,21,24), (3,15,25),
    (15,21,23), (15,21,25), (3,24,25), (21,22,23), (21,24,25) ]

/-- List of all $72$ edges `(a, b)` of $\mathscr{P}$ together with their two opposite vertices
`(c, d)` forming the two adjacent faces `{a, b, c}` and `{a, b, d}` (`a < b`, `c < d`). -/
@[expose] def polyPEdgeData : List (Fin 26 × Fin 26 × Fin 26 × Fin 26) :=
  [ (0,1,5,12), (0,2,6,22), (0,5,1,6), (0,6,2,5), (0,9,11,18), (0,11,9,12), (0,12,1,11),
    (0,15,17,23), (0,17,15,18), (0,18,9,17), (0,22,2,23), (0,23,15,22), (1,3,7,14), (1,4,5,7),
    (1,5,0,4), (1,7,3,4), (1,10,12,14), (1,12,0,10), (1,14,3,10), (2,3,8,24), (2,4,6,8),
    (2,6,0,4), (2,8,3,4), (2,21,22,24), (2,22,0,21), (2,24,3,21), (3,7,1,8), (3,8,2,7),
    (3,9,13,20), (3,13,9,14), (3,14,1,13), (3,15,19,25), (3,19,15,20), (3,20,9,19), (3,24,2,25),
    (3,25,15,24), (4,5,1,6), (4,6,2,5), (4,7,1,8), (4,8,2,7), (5,6,0,4), (7,8,3,4), (9,10,11,13),
    (9,11,0,10), (9,13,3,10), (9,16,18,20), (9,18,0,16), (9,20,3,16), (10,11,9,12), (10,12,1,11),
    (10,13,9,14), (10,14,1,13), (11,12,0,10), (13,14,3,10), (15,16,17,19), (15,17,0,16),
    (15,19,3,16), (15,21,23,25), (15,23,0,21), (15,25,3,21), (16,17,15,18), (16,18,9,17),
    (16,19,15,20), (16,20,9,19), (17,18,0,16), (19,20,3,16), (21,22,2,23), (21,23,15,22),
    (21,24,2,25), (21,25,15,24), (22,23,0,21), (24,25,3,21) ]
private def polyPEdgeList : List (Fin 26 × Fin 26) := polyPEdgeData.map fun p ↦ (p.1, p.2.1)

/-- The $48$ triangular faces of polyhedron $\mathscr{P}$ on `Fin 26`. -/
@[expose] def polyPTriangles : Finset (Finset (Fin 26)) :=
  { {0,1,5}, {0,2,6}, {0,5,6}, {1,3,7}, {1,4,5}, {1,4,7}, {2,3,8}, {2,4,6}, {2,4,8}, {3,7,8},
    {4,5,6}, {4,7,8}, {0,9,11}, {0,1,12}, {0,11,12}, {9,3,13}, {9,10,11}, {9,10,13}, {1,3,14},
    {1,10,12}, {1,10,14}, {3,13,14}, {10,11,12}, {10,13,14}, {0,15,17}, {0,9,18}, {0,17,18},
    {15,3,19}, {15,16,17}, {15,16,19}, {9,3,20}, {9,16,18}, {9,16,20}, {3,19,20}, {16,17,18},
    {16,19,20}, {0,2,22}, {0,15,23}, {0,22,23}, {2,3,24}, {2,21,22}, {2,21,24}, {15,3,25},
    {15,21,23}, {15,21,25}, {3,24,25}, {21,22,23}, {21,24,25} }
/-- The $72$ edges of polyhedron $\mathscr{P}$ on `Fin 26`. -/
@[expose] def polyPEdges : Finset (Finset (Fin 26)) := edgesOfTriangles polyPTriangles
private lemma polyPTriangles_eq_listToTris : polyPTriangles = listToTris polyPTriList := by
  simp [polyPTriangles, listToTris, polyPTriList, triSet, Finset.insert_comm (9 : Fin 26) 3,
    Finset.insert_comm (15 : Fin 26) 3]
private lemma polyPEdges_eq_listToEdges : polyPEdges = listToEdges polyPEdgeList := by
  rw [polyPEdges, polyPTriangles_eq_listToTris]
  exact edgesOfTriangles_eq_listToEdges (by decide) (by decide) (by decide)

/-- Every vertex of `Fin 26` belongs to a face of `polyPTriangles`. -/
theorem polyPTriangles_cov (v : Fin 26) : ∃ t ∈ polyPTriangles, v ∈ t :=
  polyPTriangles_eq_listToTris ▸ cover_of_sortedTris polyPTriList (by decide) v

/-- The abstract simplicial complex of polyhedron $\mathscr{P}$ on `Fin 26`. -/
@[expose] def polyPComplex : AbstractSimplicialComplex (Fin 26) :=
  complexOfTriangles polyPTriangles polyPTriangles_cov
theorem polyPTriangles_def : polyPTriangles =
    { {0,1,5}, {0,2,6}, {0,5,6}, {1,3,7}, {1,4,5}, {1,4,7}, {2,3,8}, {2,4,6}, {2,4,8}, {3,7,8},
      {4,5,6}, {4,7,8}, {0,9,11}, {0,1,12}, {0,11,12}, {9,3,13}, {9,10,11}, {9,10,13}, {1,3,14},
      {1,10,12}, {1,10,14}, {3,13,14}, {10,11,12}, {10,13,14}, {0,15,17}, {0,9,18}, {0,17,18},
      {15,3,19}, {15,16,17}, {15,16,19}, {9,3,20}, {9,16,18}, {9,16,20}, {3,19,20}, {16,17,18},
      {16,19,20}, {0,2,22}, {0,15,23}, {0,22,23}, {2,3,24}, {2,21,22}, {2,21,24}, {15,3,25},
      {15,21,23}, {15,21,25}, {3,24,25}, {21,22,23}, {21,24,25} } := rfl
theorem polyPEdges_def : polyPEdges = edgesOfTriangles polyPTriangles := rfl
@[simp] theorem polyPComplex_toPreAbstractSimplicialComplex :
    polyPComplex.toPreAbstractSimplicialComplex = precomplexOfTriangles polyPTriangles := rfl

/-- Polyhedron $\mathscr{P}$ has $48$ triangular faces. -/
theorem polyPTriangles_card : polyPTriangles.card = 48 := by
  rw [polyPTriangles_eq_listToTris]; exact card_listToTris_of_bool (by decide) (by decide)

/-- Polyhedron $\mathscr{P}$ has $72$ edges. -/
theorem polyPEdges_card : polyPEdges.card = 72 := by
  rw [polyPEdges_eq_listToEdges]; exact card_listToEdges_of_bool (by decide) (by decide)

/-- Every face of `polyPTriangles` has $3$ vertices. -/
theorem card_eq_three_of_mem_polyPTriangles {t : Finset (Fin 26)} (ht : t ∈ polyPTriangles) :
    t.card = 3 := card_eq_three_of_sortedTris (by decide) (polyPTriangles_eq_listToTris ▸ ht)

/-- Every edge of `polyPEdges` has $2$ vertices. -/
theorem card_eq_two_of_mem_polyPEdges {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    e.card = 2 := (mem_edgesOfTriangles_iff.mp he).1

/-- Polyhedron $\mathscr{P}$ is pure $2$-dimensional. -/
theorem isPure_polyPComplex : polyPComplex.toPreAbstractSimplicialComplex.IsPure 2 :=
  isPure_precomplexOfTriangles (fun _ ht ↦ card_eq_three_of_mem_polyPTriangles ht)

/-- Polyhedron $\mathscr{P}$ is a combinatorial $2$-sphere (via $22$ stellar moves from
$\partial \Delta^3$). -/
theorem isCombinatorialSphere_polyPComplex :
    polyPComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 := by
  rw [polyPComplex_toPreAbstractSimplicialComplex, polyPTriangles_eq_listToTris]
  let L₀ := [sortTri (3 : Fin 26) 21 24, sortTri 3 21 25, sortTri 3 24 25, sortTri 21 24 25]
  let steps : List (StellarStep 26) :=
    [ .face 3 21 25 15, .edge 3 21 15 24 2, .edge 2 15 3 21 0, .face 0 15 21 23,
      .edge 0 21 2 23 22, .face 0 3 15 19, .face 0 3 19 20, .edge 0 19 15 20 16,
      .edge 0 20 3 16 9, .face 0 9 16 18, .edge 0 16 15 18 17, .face 0 3 9 13,
      .face 0 3 13 14, .edge 0 13 9 14 10, .edge 0 14 3 10 1, .face 0 1 10 12,
      .edge 0 10 9 12 11, .edge 0 3 1 2 8, .edge 0 8 1 2 4, .edge 1 8 3 4 7,
      .face 0 2 4 6, .edge 0 4 1 6 5 ]
  exact isCombinatorialSphere_of_runChainValid (a := 3) (b := 21) (c := 24) (d := 25)
    (by decide) rfl (by decide : runChainValid L₀ steps polyPTriList = true)

/-! #### Symmetries and $D_4$-Orbits of $\mathscr{P}$ -/

/-- The rotation permutation `rotKIdx` preserves the triangle set of $\mathscr{P}$. -/
@[simp] theorem polyPTriangles_image_rotKIdx :
    polyPTriangles.image (Finset.image rotKIdx) = polyPTriangles := by
  rw [polyPTriangles_eq_listToTris]; exact listToTris_image_equiv rotKIdx (by decide) (by decide)

/-- The involution `rotLIdx` preserves the triangle set of $\mathscr{P}$. -/
@[simp] theorem polyPTriangles_image_rotLIdx :
    polyPTriangles.image (Finset.image rotLIdx) = polyPTriangles := by
  rw [polyPTriangles_eq_listToTris]; exact listToTris_image_equiv rotLIdx (by decide) (by decide)

/-- The rotation permutation `rotKIdx` preserves the edge set of $\mathscr{P}$. -/
@[simp] theorem polyPEdges_image_rotKIdx :
    polyPEdges.image (Finset.image rotKIdx) = polyPEdges :=
  edgesOfTriangles_image_equiv rotKIdx polyPTriangles_image_rotKIdx

/-- The involution `rotLIdx` preserves the edge set of $\mathscr{P}$. -/
@[simp] theorem polyPEdges_image_rotLIdx :
    polyPEdges.image (Finset.image rotLIdx) = polyPEdges :=
  edgesOfTriangles_image_equiv rotLIdx polyPTriangles_image_rotLIdx

/-- Membership in `polyPTriangles` is invariant under `rotKIdx`. -/
theorem mem_polyPTriangles_image_rotKIdx {t : Finset (Fin 26)} (ht : t ∈ polyPTriangles) :
    t.image rotKIdx ∈ polyPTriangles := polyPTriangles_image_rotKIdx ▸ Finset.mem_image_of_mem _ ht

/-- Membership in `polyPTriangles` is invariant under `rotLIdx`. -/
theorem mem_polyPTriangles_image_rotLIdx {t : Finset (Fin 26)} (ht : t ∈ polyPTriangles) :
    t.image rotLIdx ∈ polyPTriangles := polyPTriangles_image_rotLIdx ▸ Finset.mem_image_of_mem _ ht

/-- Membership in `polyPEdges` is invariant under `rotKIdx`. -/
theorem mem_polyPEdges_image_rotKIdx {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    e.image rotKIdx ∈ polyPEdges := polyPEdges_image_rotKIdx ▸ Finset.mem_image_of_mem _ he

/-- Membership in `polyPEdges` is invariant under `rotLIdx`. -/
theorem mem_polyPEdges_image_rotLIdx {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    e.image rotLIdx ∈ polyPEdges := polyPEdges_image_rotLIdx ▸ Finset.mem_image_of_mem _ he

/-- The simplicial complex `polyPComplex` is invariant under `rotKIdx`. -/
theorem map_polyPComplex_rotKIdx :
    polyPComplex.toPreAbstractSimplicialComplex.map rotKIdx =
      polyPComplex.toPreAbstractSimplicialComplex := by
  rw [polyPComplex_toPreAbstractSimplicialComplex, map_precomplexOfTriangles,
    polyPTriangles_image_rotKIdx]

/-- The simplicial complex `polyPComplex` is invariant under `rotLIdx`. -/
theorem map_polyPComplex_rotLIdx :
    polyPComplex.toPreAbstractSimplicialComplex.map rotLIdx =
      polyPComplex.toPreAbstractSimplicialComplex := by
  rw [polyPComplex_toPreAbstractSimplicialComplex, map_precomplexOfTriangles,
    polyPTriangles_image_rotLIdx]

/-- Six $D_4$-orbit representatives generating all $48$ faces of polyhedron $\mathscr{P}$. -/
@[expose] def polyPOrbitFaceReps : Finset (Finset (Fin 26)) :=
  {{0, 1, 5}, {0, 2, 6}, {0, 5, 6}, {1, 4, 5}, {1, 4, 7}, {4, 5, 6}}
theorem polyPOrbitFaceReps_def :
    polyPOrbitFaceReps = {{0, 1, 5}, {0, 2, 6}, {0, 5, 6}, {1, 4, 5}, {1, 4, 7}, {4, 5, 6}} := rfl
private def polyPOrbitRepList : List (Fin 26 × Fin 26 × Fin 26) :=
  [(0, 1, 5), (0, 2, 6), (0, 5, 6), (1, 4, 5), (1, 4, 7), (4, 5, 6)]
private def orbitTrisExpanded : List (Fin 26 × Fin 26 × Fin 26) :=
  polyPOrbitRepList.flatMap fun r ↦ [0, 1, 2, 3].flatMap fun k ↦
    [ sortTri (rotKIdx^[k] r.1) (rotKIdx^[k] r.2.1) (rotKIdx^[k] r.2.2),
      sortTri (rotLIdx (rotKIdx^[k] r.1)) (rotLIdx (rotKIdx^[k] r.2.1))
        (rotLIdx (rotKIdx^[k] r.2.2)) ]
private lemma orbitTrisExpanded_eq_polyPTriangles :
    (polyPOrbitFaceReps.biUnion fun r ↦ (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      {r.image (rotKIdx^[k.1]), (r.image (rotKIdx^[k.1])).image rotLIdx}) = polyPTriangles := by
  have hreps : polyPOrbitFaceReps = listToTris polyPOrbitRepList := by
    simp [polyPOrbitFaceReps, listToTris, polyPOrbitRepList, triSet]
  have hsame : sameTris orbitTrisExpanded polyPTriList = true := by decide
  rw [hreps, biUnion_dihedral_eq_listToTris, ← orbitTrisExpanded,
    listToTris_eq_of_sameTris hsame, polyPTriangles_eq_listToTris]

/-- Every face of $\mathscr{P}$ is an image of one of the $6$ representatives in
`polyPOrbitFaceReps` under $K^k$ or $L \circ K^k$ ($k \in \mathrm{Fin}\ 4$). -/
theorem mem_polyPTriangles_iff_orbit {t : Finset (Fin 26)} :
    t ∈ polyPTriangles ↔ ∃ r ∈ polyPOrbitFaceReps, ∃ k : Fin 4,
      t = r.image (rotKIdx^[k.1]) ∨ t = (r.image (rotKIdx^[k.1])).image rotLIdx := by
  rw [← orbitTrisExpanded_eq_polyPTriangles]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]

/-! #### Adjacent-Face Edge Pairings and Edge Partition of $\mathscr{P}$ -/
private lemma polyPEdgeData_check :
    edgeDataValid polyPTriList polyPEdgeList polyPEdgeData = true := by decide
private lemma polyPEdges_covered_by_edgeData :
    polyPEdgeList.all
      (fun e ↦ polyPEdgeData.any (fun p ↦ e.1 == p.1 && e.2 == p.2.1)) = true := by decide

/-- Every tuple `(a, b, c, d)` in `polyPEdgeData` gives the two adjacent faces `{a, b, c}` and
`{a, b, d}` of `{a, b}` in `polyPTriangles`. -/
theorem polyPEdgeData_spec {a b c d : Fin 26} (h : (a, b, c, d) ∈ polyPEdgeData) :
    a < b ∧ c < d ∧ ({a, b, c, d} : Finset (Fin 26)).card = 4 ∧
      ({a, b} : Finset (Fin 26)) ∈ polyPEdges ∧ ({a, b, c} : Finset (Fin 26)) ∈ polyPTriangles ∧
      ({a, b, d} : Finset (Fin 26)) ∈ polyPTriangles ∧
      ∀ t ∈ polyPTriangles, ({a, b} : Finset (Fin 26)) ⊆ t →
        t = {a, b, c} ∨ t = {a, b, d} :=
  edgeData_spec_aux polyPTriangles_eq_listToTris polyPEdges_eq_listToEdges polyPEdgeData_check h

/-- Every edge `e ∈ polyPEdges` corresponds to a tuple in `polyPEdgeData`. -/
theorem exists_mem_polyPEdgeData_of_mem_polyPEdges {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    ∃ a b c d : Fin 26, (a, b, c, d) ∈ polyPEdgeData ∧ e = {a, b} :=
  exists_edgeData_aux polyPEdges_eq_listToEdges polyPEdges_covered_by_edgeData he

/-- Every edge `e ∈ polyPEdges` belongs to exactly two triangles of `polyPTriangles`. -/
theorem exists_two_triangles_of_mem_polyPEdges {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    ∃ c d : Fin 26, c ≠ d ∧ c ∉ e ∧ d ∉ e ∧ insert c e ∈ polyPTriangles ∧
      insert d e ∈ polyPTriangles ∧
      ∀ t ∈ polyPTriangles, e ⊆ t → t = insert c e ∨ t = insert d e :=
  exists_two_triangles_aux polyPTriangles_eq_listToTris polyPEdges_eq_listToEdges
    polyPEdgeData_check polyPEdges_covered_by_edgeData he

/-- Returns the two opposite vertices `(c, d)` of an edge `{u, v}` in polyhedron $\mathscr{P}$,
ordered by `c < d` when `{u, v} ∈ polyPEdges` and `(u, v)` otherwise. -/
@[expose] def polyPOppVertices (u v : Fin 26) : Fin 26 × Fin 26 := findOpp polyPEdgeData u v

/-- Specification of `polyPOppVertices` for any edge `{u, v} ∈ polyPEdges`. -/
theorem polyPOppVertices_spec {u v : Fin 26} (huv : ({u, v} : Finset (Fin 26)) ∈ polyPEdges) :
    let c := (polyPOppVertices u v).1; let d := (polyPOppVertices u v).2
    c < d ∧ c ∉ ({u, v} : Finset (Fin 26)) ∧ d ∉ ({u, v} : Finset (Fin 26)) ∧
      ({u, v, c} : Finset (Fin 26)) ∈ polyPTriangles ∧
      ({u, v, d} : Finset (Fin 26)) ∈ polyPTriangles ∧
      ∀ t ∈ polyPTriangles, ({u, v} : Finset (Fin 26)) ⊆ t →
        t = {u, v, c} ∨ t = {u, v, d} :=
  oppVertices_spec_aux polyPTriangles_eq_listToTris polyPEdges_eq_listToEdges
    polyPEdgeData_check polyPEdges_covered_by_edgeData huv

/-- The $7$ Bricard edges of $\mathscr{B}$ surviving in $\mathscr{P} \cap \mathscr{M}$. -/
@[expose] def bricardBaseEdges : Finset (Finset (Fin 26)) :=
  {{0, 5}, {0, 6}, {1, 5}, {2, 6}, {4, 5}, {4, 6}, {5, 6}}
theorem bricardBaseEdges_def : bricardBaseEdges =
    {{0, 5}, {0, 6}, {1, 5}, {2, 6}, {4, 5}, {4, 6}, {5, 6}} := rfl

/-- All $56$ Bricard edges of $\mathscr{P}$ (images under `rotKIdx` and `rotLIdx`). -/
@[expose] def bricardEdges : Finset (Finset (Fin 26)) :=
  bricardBaseEdges.biUnion fun e ↦ (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
    {e.image (rotKIdx^[k.1]), (e.image (rotKIdx^[k.1])).image rotLIdx}

/-- The $2$ base edges $T_2 C_2$ and $T_3 C_2$ of the first non-Bricard orbit of $\mathscr{P}$. -/
@[expose] def lemma6BaseEdges : Finset (Finset (Fin 26)) := {{1, 4}, {2, 4}}
theorem lemma6BaseEdges_def : lemma6BaseEdges = {{1, 4}, {2, 4}} := rfl

/-- All $8$ edges in the `rotKIdx`-orbit of `lemma6BaseEdges`. -/
@[expose] def lemma6Edges : Finset (Finset (Fin 26)) :=
  lemma6BaseEdges.biUnion fun e ↦
    (Finset.univ : Finset (Fin 4)).image fun k ↦ e.image (rotKIdx^[k.1])

/-- The $2$ base edges $T_1 T_3$ and $T_2 T_4$ of the second non-Bricard orbit of $\mathscr{P}$. -/
@[expose] def lemma7BaseEdges : Finset (Finset (Fin 26)) := {{0, 2}, {1, 3}}
theorem lemma7BaseEdges_def : lemma7BaseEdges = {{0, 2}, {1, 3}} := rfl

/-- All $8$ edges in the `rotKIdx`-orbit of `lemma7BaseEdges`. -/
@[expose] def lemma7Edges : Finset (Finset (Fin 26)) :=
  lemma7BaseEdges.biUnion fun e ↦
    (Finset.univ : Finset (Fin 4)).image fun k ↦ e.image (rotKIdx^[k.1])
private def bricardPairList : List (Fin 26 × Fin 26) :=
  [(0, 5), (0, 6), (1, 5), (2, 6), (4, 5), (4, 6), (5, 6)].flatMap fun p ↦
    [0, 1, 2, 3].flatMap fun k ↦ [sortPair (rotKIdx^[k] p.1) (rotKIdx^[k] p.2),
      sortPair (rotLIdx (rotKIdx^[k] p.1)) (rotLIdx (rotKIdx^[k] p.2))]
private def lemma6PairList : List (Fin 26 × Fin 26) :=
  [(1, 4), (2, 4)].flatMap fun p ↦
    [0, 1, 2, 3].map fun k ↦ sortPair (rotKIdx^[k] p.1) (rotKIdx^[k] p.2)
private def lemma7PairList : List (Fin 26 × Fin 26) :=
  [(0, 2), (1, 3)].flatMap fun p ↦
    [0, 1, 2, 3].map fun k ↦ sortPair (rotKIdx^[k] p.1) (rotKIdx^[k] p.2)
private lemma bricardEdges_eq_listToEdges : bricardEdges = listToEdges bricardPairList := by
  have hbase : bricardBaseEdges =
      listToEdges [(0, 5), (0, 6), (1, 5), (2, 6), (4, 5), (4, 6), (5, 6)] := by
    simp [bricardBaseEdges, listToEdges, pairSet]
  rw [bricardEdges, hbase, biUnion_dihedral_eq_listToEdges]; rfl
private lemma lemma6Edges_eq_listToEdges : lemma6Edges = listToEdges lemma6PairList := by
  have hbase : lemma6BaseEdges = listToEdges [(1, 4), (2, 4)] := by
    simp [lemma6BaseEdges, listToEdges, pairSet]
  rw [lemma6Edges, hbase, biUnion_rotK_eq_listToEdges]; rfl
private lemma lemma7Edges_eq_listToEdges : lemma7Edges = listToEdges lemma7PairList := by
  have hbase : lemma7BaseEdges = listToEdges [(0, 2), (1, 3)] := by
    simp [lemma7BaseEdges, listToEdges, pairSet]
  rw [lemma7Edges, hbase, biUnion_rotK_eq_listToEdges]; rfl
private lemma disjoint_listToEdges_of_bool {n : ℕ} {E₁ E₂ : List (Fin n × Fin n)}
    (h1 : E₁.all (fun p ↦ decide (p.1 < p.2)) = true)
    (h2 : E₂.all (fun p ↦ decide (p.1 < p.2)) = true)
    (hdisj : E₁.all (fun p ↦ !E₂.contains p) = true) :
    Disjoint (listToEdges E₁) (listToEdges E₂) := by
  refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
  simp only [listToEdges, pairSet, List.mem_toFinset, List.mem_map] at he1 he2
  obtain ⟨p₁, hp1, rfl⟩ := he1; obtain ⟨p₂, hp2, hp⟩ := he2
  have heqp := sorted_pairSet_inj (of_decide_eq_true (List.all_eq_true.mp h2 p₂ hp2))
    (of_decide_eq_true (List.all_eq_true.mp h1 p₁ hp1)) hp
  subst heqp
  have hnc := List.all_eq_true.mp hdisj p₂ hp1
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnc
  exact hnc hp2
/-- The Bricard edge union `bricardEdges` of $\mathscr{P}$ contains $56$ edges. -/
theorem bricardEdges_card : bricardEdges.card = 56 :=
  bricardEdges_eq_listToEdges ▸ card_listToEdges_of_bool (by decide) (by decide)
/-- The rotational edge orbit `lemma6Edges` of $\mathscr{P}$ contains $8$ edges. -/
theorem lemma6Edges_card : lemma6Edges.card = 8 :=
  lemma6Edges_eq_listToEdges ▸ card_listToEdges_of_bool (by decide) (by decide)
/-- The rotational edge orbit `lemma7Edges` of $\mathscr{P}$ contains $8$ edges. -/
theorem lemma7Edges_card : lemma7Edges.card = 8 :=
  lemma7Edges_eq_listToEdges ▸ card_listToEdges_of_bool (by decide) (by decide)
/-- The edge subsets `bricardEdges` and `lemma6Edges` are disjoint. -/
theorem disjoint_bricardEdges_lemma6Edges : Disjoint bricardEdges lemma6Edges := by
  rw [bricardEdges_eq_listToEdges, lemma6Edges_eq_listToEdges]
  exact disjoint_listToEdges_of_bool (by decide) (by decide) (by decide)
/-- The edge subsets `bricardEdges` and `lemma7Edges` are disjoint. -/
theorem disjoint_bricardEdges_lemma7Edges : Disjoint bricardEdges lemma7Edges := by
  rw [bricardEdges_eq_listToEdges, lemma7Edges_eq_listToEdges]
  exact disjoint_listToEdges_of_bool (by decide) (by decide) (by decide)
/-- The edge subsets `lemma6Edges` and `lemma7Edges` are disjoint. -/
theorem disjoint_lemma6Edges_lemma7Edges : Disjoint lemma6Edges lemma7Edges := by
  rw [lemma6Edges_eq_listToEdges, lemma7Edges_eq_listToEdges]
  exact disjoint_listToEdges_of_bool (by decide) (by decide) (by decide)

/-- Partition of all $72$ edges of polyhedron $\mathscr{P}$ into $56$ Bricard edges (`bricardEdges`)
and two $8$-edge orbits (`lemma6Edges` and `lemma7Edges`). -/
theorem polyPEdges_eq_bricard_union_lemma6_union_lemma7 :
    polyPEdges = bricardEdges ∪ lemma6Edges ∪ lemma7Edges := by
  have hall : (polyPEdgeList.all (fun p ↦
      bricardPairList.contains p || lemma6PairList.contains p || lemma7PairList.contains p) &&
      bricardPairList.all (fun p ↦ polyPEdgeList.contains p) &&
      lemma6PairList.all (fun p ↦ polyPEdgeList.contains p) &&
      lemma7PairList.all (fun p ↦ polyPEdgeList.contains p)) = true := by decide
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hall
  rw [polyPEdges_eq_listToEdges, bricardEdges_eq_listToEdges, lemma6Edges_eq_listToEdges,
    lemma7Edges_eq_listToEdges]
  ext e; simp only [listToEdges, pairSet, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; rcases hall.1.1.1 p hp with (h1 | h2) | h3
    · exact Or.inl (Or.inl ⟨p, h1, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, h2, rfl⟩)
    · exact Or.inr ⟨p, h3, rfl⟩
  · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact ⟨p, hall.1.1.2 p hp, rfl⟩
    · exact ⟨p, hall.1.2 p hp, rfl⟩
    · exact ⟨p, hall.2 p hp, rfl⟩

/-- Every edge of $\mathscr{P}$ belongs to `bricardEdges`, `lemma6Edges`, or `lemma7Edges`. -/
theorem mem_polyPEdges_trichotomy {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    e ∈ bricardEdges ∨ e ∈ lemma6Edges ∨ e ∈ lemma7Edges := by
  rw [polyPEdges_eq_bricard_union_lemma6_union_lemma7] at he
  simpa only [Finset.mem_union, or_assoc] using he

end PolyhedronP

end FlexibleDihedralAngles
