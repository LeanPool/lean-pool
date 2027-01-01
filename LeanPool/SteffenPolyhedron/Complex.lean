/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/Complex.lean`.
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

public import LeanPool.SteffenPolyhedron.PaperLib.Models
public import LeanPool.SteffenPolyhedron.PaperLib.TripleCross

/-!
# Combinatorial Triangulation of Steffen's Polyhedron (`arXiv:2508.02392`)

Formalization of the 9-vertex, 21-edge, 14-triangle abstract simplicial complex underlying
Steffen's flexible polyhedron (`Fin 9`, with `0..8` corresponding to $v_1,\dots,v_9$), its
symmetric exact edge lengths, and its coherently oriented triangle list.

We prove finiteness, connectedness, pure $2$-dimensionality, dimension $2$, closed surface
triangulation, combinatorial orientability, the face vector $(f_0, f_1, f_2) = (9, 21, 14)$,
Euler characteristic $\chi = 2$, the combinatorial sphere triangulation predicate
`IsSphereTriangulation`, and the closed oriented surface predicate
`EuclideanGeometry.IsClosedTriSurface`.

## Main declarations

- `SteffenPolyhedron.steffenTriangleTuples`,
  `SteffenPolyhedron.steffenTriangleTuples_def`,
  `SteffenPolyhedron.steffenComplex`, `SteffenPolyhedron.steffenComplex_def`,
  `SteffenPolyhedron.mem_steffenComplex_iff`:
  the 14 sorted triangle triples and Steffen's abstract simplicial complex on `Fin 9`.
- `SteffenPolyhedron.steffenEdgePairs`, `SteffenPolyhedron.steffenEdgePairs_def`,
  `SteffenPolyhedron.mem_steffenComplex_card_two_iff`,
  `SteffenPolyhedron.mem_steffenComplex_card_three_iff`:
  exact enumeration of the 21 edges and 14 triangles.
- `SteffenPolyhedron.steffenEdgeLength`,
  `SteffenPolyhedron.steffenEdgeLength_def`,
  `SteffenPolyhedron.steffenEdgeLength_symm`,
  `SteffenPolyhedron.steffenEdgeLength_self`,
  `SteffenPolyhedron.steffenEdgeLength_pos_iff`:
  symmetric exact edge lengths assigned by the development.
- `SteffenPolyhedron.steffenOrientedFaces`,
  `SteffenPolyhedron.steffenOrientedFaces_def`,
  `SteffenPolyhedron.isClosedTriSurface_steffenOrientedFaces`:
  coherently oriented faces and closed oriented surface verification.
- `SteffenPolyhedron.steffenComplex_isFinite`,
  `SteffenPolyhedron.steffenComplex_isConnected`,
  `SteffenPolyhedron.steffenComplex_isPure_two`,
  `SteffenPolyhedron.steffenComplex_dimension_eq_two`,
  `SteffenPolyhedron.steffenComplex_isClosedSurfaceTriangulation`,
  `SteffenPolyhedron.steffenComplex_isCombinatoriallyOrientable`,
  `SteffenPolyhedron.steffenComplex_faceCount_zero`,
  `SteffenPolyhedron.steffenComplex_faceCount_one`,
  `SteffenPolyhedron.steffenComplex_faceCount_two`,
  `SteffenPolyhedron.steffenComplex_eulerChar_eq_two`,
  `SteffenPolyhedron.steffenComplex_isSphereTriangulation`:
  combinatorial invariants and sphere triangulation theorem for `steffenComplex`.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - `\label{sec1}`, `\label{fig1}`: 9-vertex sphere-homeomorphic triangulation
    without boundary and exact edge lengths (`steffenTriangleTuples`, `steffenComplex`,
    `steffenEdgePairs`, `steffenEdgeLength`, `steffenComplex_isSphereTriangulation`).
  - `\label{sec4}`: coherent face orientation (`steffenOrientedFaces`,
    `isClosedTriSurface_steffenOrientedFaces`).

## Formalization Notes

None.
-/

namespace SteffenPolyhedron

@[expose] public section

/-- The 14 sorted triangle triples `(a, b, c)` in `Fin 9` forming the $2$-simplices of Steffen's
polyhedron, with `0..8` corresponding to $v_1,\dots,v_9$. -/
def steffenTriangleTuples : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 4, 5), (0, 3, 5), (2, 4, 8), (4, 5, 8),
   (3, 5, 8), (1, 2, 6), (1, 6, 7), (1, 3, 7), (2, 6, 8), (6, 7, 8), (3, 7, 8)]

/-- Definitional equation for `SteffenPolyhedron.steffenTriangleTuples`. -/
theorem steffenTriangleTuples_def :
    steffenTriangleTuples =
      [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 4, 5), (0, 3, 5), (2, 4, 8), (4, 5, 8),
       (3, 5, 8), (1, 2, 6), (1, 6, 7), (1, 3, 7), (2, 6, 8), (6, 7, 8), (3, 7, 8)] := rfl

/-- The 21 sorted edge pairs `(a, b)` with `a < b` in `Fin 9` of Steffen's polyhedron. -/
def steffenEdgePairs : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (2, 4), (2, 6),
   (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]

/-- Definitional equation for `SteffenPolyhedron.steffenEdgePairs`. -/
theorem steffenEdgePairs_def :
    steffenEdgePairs =
      [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (2, 4), (2, 6),
       (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)] := rfl

/-- The natural-valued edge-length table, with zero for diagonals and nonedges. -/
def steffenEdgeLengthNat (i j : Fin 9) : ℕ :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => 17
  | 0, 2 | 0, 3 | 1, 2 | 1, 3 => 12
  | 2, 4 | 3, 5 | 2, 6 | 3, 7 => 5
  | 0, 4 | 0, 5 | 1, 6 | 1, 7 | 2, 8 | 3, 8 => 10
  | 4, 5 | 6, 7 => 11
  | 4, 8 | 5, 8 | 6, 8 | 7, 8 => 12
  | _, _ => 0

/-- Exact symmetric edge-length assignment on `Fin 9` from the development of Steffen's polyhedron,
returning `0` on non-edges and diagonals. -/
def steffenEdgeLength (i j : Fin 9) : ℝ :=
  steffenEdgeLengthNat i j

/-- Explicit evaluation of `SteffenPolyhedron.steffenEdgeLength`. -/
theorem steffenEdgeLength_def (i j : Fin 9) :
    steffenEdgeLength i j =
      match min i.val j.val, max i.val j.val with
      | 0, 1 => 17
      | 0, 2 | 0, 3 | 1, 2 | 1, 3 => 12
      | 2, 4 | 3, 5 | 2, 6 | 3, 7 => 5
      | 0, 4 | 0, 5 | 1, 6 | 1, 7 | 2, 8 | 3, 8 => 10
      | 4, 5 | 6, 7 => 11
      | 4, 8 | 5, 8 | 6, 8 | 7, 8 => 12
      | _, _ => 0 := by
  unfold steffenEdgeLength steffenEdgeLengthNat
  split <;> norm_num

/-- Boolean membership of vertex `x : Fin 9` in triangle triple `t : Fin 9 × Fin 9 × Fin 9`. -/
def inTriBool (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) : Bool :=
  x == t.1 || x == t.2.1 || x == t.2.2

/-- Coherently oriented list of the 14 triangular faces of Steffen's polyhedron. -/
def steffenOrientedFaces : List (Fin 3 → Fin 9) :=
  [ ![0, 1, 2], ![0, 3, 1], ![0, 2, 4], ![0, 4, 5], ![0, 5, 3], ![2, 8, 4], ![4, 8, 5],
    ![3, 5, 8], ![1, 6, 2], ![1, 7, 6], ![1, 3, 7], ![2, 6, 8], ![6, 7, 8], ![3, 8, 7] ]

/-- Definitional equation for `SteffenPolyhedron.steffenOrientedFaces`. -/
theorem steffenOrientedFaces_def :
    steffenOrientedFaces =
      [ ![0, 1, 2], ![0, 3, 1], ![0, 2, 4], ![0, 4, 5], ![0, 5, 3], ![2, 8, 4], ![4, 8, 5],
        ![3, 5, 8], ![1, 6, 2], ![1, 7, 6], ![1, 3, 7], ![2, 6, 8], ![6, 7, 8], ![3, 8, 7] ] :=
  rfl

end

public section

/-- The Boolean triangle membership test agrees with membership in the vertex finset. -/
lemma inTriBool_iff (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) :
    inTriBool x t = true ↔ x ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 9)) := by
  simp [inTriBool, Finset.mem_insert, Finset.mem_singleton, or_assoc]

private def triFin (t : Fin 9 × Fin 9 × Fin 9) : Finset (Fin 9) := {t.1, t.2.1, t.2.2}
private def hasEdge (u w : Fin 9) : Bool :=
  u != w && steffenTriangleTuples.any fun t ↦ inTriBool u t && inTriBool w t
private def hasTri (v u w : Fin 9) : Bool :=
  u != w && v != u && v != w &&
    steffenTriangleTuples.any fun t ↦ inTriBool v t && inTriBool u t && inTriBool w t
private def degB (adj : Fin 9 → Fin 9 → Bool) (u : Fin 9) : ℕ :=
  ((List.finRange 9).filter (adj u)).length
private def chainP : List (Fin 9) → List (Fin 9 × Fin 9)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: chainP (b :: r)

private lemma mem_triFin_iff_inTriBool {t : Fin 9 × Fin 9 × Fin 9} {v : Fin 9} :
    v ∈ triFin t ↔ inTriBool v t = true :=
  (inTriBool_iff v t).symm

private lemma card_triple {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin 9)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma sorted_card3 {t : Fin 9 × Fin 9 × Fin 9} (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    (triFin t).card = 3 :=
  card_triple h.1.ne (h.1.trans h.2).ne h.2.ne

private lemma sorted_triFin_inj {t₁ t₂ : Fin 9 × Fin 9 × Fin 9}
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h2 : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : triFin t₁ = triFin t₂) : t₁ = t₂ := by
  have hm : ∀ x, x ∈ triFin t₁ ↔ x ∈ triFin t₂ := fun x ↦ by rw [heq]
  simp only [triFin, Finset.mem_insert, Finset.mem_singleton] at hm
  have a1 := (hm t₁.1).mp (Or.inl rfl)
  have b1 := (hm t₁.2.1).mp (Or.inr (Or.inl rfl))
  have c1 := (hm t₁.2.2).mp (Or.inr (Or.inr rfl))
  have a2 := (hm t₂.1).mpr (Or.inl rfl)
  have b2 := (hm t₂.2.1).mpr (Or.inr (Or.inl rfl))
  have c2 := (hm t₂.2.2).mpr (Or.inr (Or.inr rfl))
  rcases t₁ with ⟨x₁, y₁, z₁⟩
  rcases t₂ with ⟨x₂, y₂, z₂⟩
  simp only [Prod.mk.injEq] at *
  exact ⟨by omega, by omega, by omega⟩

private lemma sorted_pair_inj {p₁ p₂ : Fin 9 × Fin 9} (h1 : p₁.1 < p₁.2) (h2 : p₂.1 < p₂.2)
    (heq : ({p₁.1, p₁.2} : Finset (Fin 9)) = {p₂.1, p₂.2}) : p₁ = p₂ := by
  have hm : ∀ x, x ∈ ({p₁.1, p₁.2} : Finset (Fin 9)) ↔ x ∈ ({p₂.1, p₂.2} : Finset (Fin 9)) :=
    fun x ↦ by rw [heq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have a1 := (hm p₁.1).mp (Or.inl rfl)
  have b1 := (hm p₁.2).mp (Or.inr rfl)
  have a2 := (hm p₂.1).mpr (Or.inl rfl)
  have b2 := (hm p₂.2).mpr (Or.inr rfl)
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  simp only [Prod.mk.injEq] at *
  exact ⟨by omega, by omega⟩

private lemma steffen_tris_sorted :
    steffenTriangleTuples.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by
  decide

private lemma steffen_tris_cover_bool :
    (List.finRange 9).all (fun v ↦ steffenTriangleTuples.any (fun t ↦ inTriBool v t)) = true := by
  decide

private lemma steffen_cover (v : Fin 9) :
    ∃ t ∈ (steffenTriangleTuples.map triFin).toFinset, v ∈ t := by
  obtain ⟨t, htL, htv⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp steffen_tris_cover_bool v (List.mem_finRange v))
  exact ⟨triFin t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
    mem_triFin_iff_inTriBool.mpr htv⟩

/-- Steffen's 9-vertex abstract simplicial complex on `Fin 9`, generated by the 14 triangles in
`steffenTriangleTuples`. -/
def steffenComplex : AbstractSimplicialComplex (Fin 9) :=
  AbstractSimplicialComplex.ofTriangles (steffenTriangleTuples.map triFin).toFinset steffen_cover

/-- Definitional equation for the face set of `SteffenPolyhedron.steffenComplex`. -/
theorem steffenComplex_def :
    steffenComplex.faces = {σ : Finset (Fin 9) |
      σ.Nonempty ∧ ∃ t ∈ steffenTriangleTuples, σ ⊆ {t.1, t.2.1, t.2.2}} := by
  rw [steffenComplex, AbstractSimplicialComplex.ofTriangles_def]
  ext σ
  simp [triFin]

/-- Membership characterization for `SteffenPolyhedron.steffenComplex`. -/
@[simp, grind =]
theorem mem_steffenComplex_iff {σ : Finset (Fin 9)} :
    σ ∈ steffenComplex ↔ σ.Nonempty ∧ ∃ t ∈ steffenTriangleTuples, σ ⊆ {t.1, t.2.1, t.2.2} := by
  rw [steffenComplex, AbstractSimplicialComplex.mem_ofTriangles_iff]
  simp [triFin]

/-- `steffenEdgeLength` is symmetric in its two vertex arguments. -/
theorem steffenEdgeLength_symm (i j : Fin 9) :
    steffenEdgeLength i j = steffenEdgeLength j i := by
  rw [steffenEdgeLength_def, steffenEdgeLength_def, Nat.min_comm, Nat.max_comm]

/-- `steffenEdgeLength` vanishes on the diagonal. -/
@[simp]
theorem steffenEdgeLength_self (i : Fin 9) : steffenEdgeLength i i = 0 := by
  rw [steffenEdgeLength_def, min_self, max_self]
  fin_cases i <;> simp

private lemma steffen_tris_edges_bool :
    steffenTriangleTuples.all (fun t ↦
      let vs := [t.1, t.2.1, t.2.2]
      vs.all fun x ↦ vs.all fun y ↦ (x == y) || decide ((min x y, max x y) ∈ steffenEdgePairs)) =
      true := by
  decide

private lemma steffen_edges_bool :
    steffenEdgePairs.all (fun p ↦
      decide (p.1 < p.2) &&
        steffenTriangleTuples.any (fun t ↦ inTriBool p.1 t && inTriBool p.2 t)) =
      true := by
  decide

/-- Exact characterization of the 21 edges ($1$-simplices) of `steffenComplex` via
`steffenEdgePairs`. -/
theorem mem_steffenComplex_card_two_iff (σ : Finset (Fin 9)) :
    σ ∈ steffenComplex ∧ σ.card = 2 ↔ ∃ p ∈ steffenEdgePairs, σ = {p.1, p.2} := by
  constructor
  · rintro ⟨hσ, hcard⟩
    obtain ⟨_, t, ht, hsub⟩ := mem_steffenComplex_iff.mp hσ
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ [t.1, t.2.1, t.2.2] := by
      simpa using hsub (Finset.mem_insert_self a {b})
    have hb : b ∈ [t.1, t.2.1, t.2.2] := by
      simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      steffen_tris_edges_bool t ht) a ha) b hb
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hp : (min a b, max a b) ∈ steffenEdgePairs := hchk.resolve_left hab
    refine ⟨(min a b, max a b), hp, ?_⟩
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, Finset.pair_comm]
  · rintro ⟨p, hp, rfl⟩
    have hchk := List.all_eq_true.mp steffen_edges_bool p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hchk
    obtain ⟨hlt, t, ht, hta, htb⟩ := hchk
    refine ⟨mem_steffenComplex_iff.mpr ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩,
      Finset.card_pair hlt.ne⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨by simpa [triFin] using mem_triFin_iff_inTriBool.mpr hta,
      by simpa [triFin] using mem_triFin_iff_inTriBool.mpr htb⟩

/-- Exact characterization of the 14 triangles ($2$-simplices) of `steffenComplex` via
`steffenTriangleTuples`. -/
theorem mem_steffenComplex_card_three_iff (σ : Finset (Fin 9)) :
    σ ∈ steffenComplex ∧ σ.card = 3 ↔ ∃ t ∈ steffenTriangleTuples, σ = {t.1, t.2.1, t.2.2} := by
  have hsort : ∀ t ∈ steffenTriangleTuples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp steffen_tris_sorted t ht)
  constructor
  · rintro ⟨hσ, hcard⟩
    obtain ⟨_, t, ht, hsub⟩ := mem_steffenComplex_iff.mp hσ
    exact ⟨t, ht, Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard]; exact (sorted_card3 (hsort t ht)).le)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_steffenComplex_iff.mpr ⟨Finset.insert_nonempty _ _, t, ht, Finset.Subset.rfl⟩,
      sorted_card3 (hsort t ht)⟩

private lemma steffenEdgePairs_lt {p : Fin 9 × Fin 9} (hp : p ∈ steffenEdgePairs) :
    p.1 < p.2 := by
  have h := List.all_eq_true.mp steffen_edges_bool p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- `steffenEdgeLength i j` is strictly positive if and only if `{i, j}` is an edge of
`steffenComplex`. -/
theorem steffenEdgeLength_pos_iff (i j : Fin 9) :
    0 < steffenEdgeLength i j ↔ steffenComplex.oneSkeleton.Adj i j := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, steffenEdgeLength, Nat.cast_pos]
  have hchk : ∀ a b : Fin 9,
      0 < steffenEdgeLengthNat a b ↔ a ≠ b ∧ (min a b, max a b) ∈ steffenEdgePairs := by
    decide
  rw [hchk i j]
  refine and_congr_right fun hij ↦ ?_
  have hpair : ({i, j} : Finset (Fin 9)) = {min i j, max i j} := by
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, Finset.pair_comm]
  constructor
  · intro hp
    exact ((mem_steffenComplex_card_two_iff {i, j}).mpr ⟨(min i j, max i j), hp, hpair⟩).1
  · intro hm
    obtain ⟨p, hp, hpeq⟩ := (mem_steffenComplex_card_two_iff {i, j}).mp
      ⟨hm, Finset.card_pair hij⟩
    have hp_lt : p.1 < p.2 := steffenEdgePairs_lt hp
    have hmin_lt : min i j < max i j := by
      rcases lt_or_gt_of_ne hij with h | h <;>
        [simpa [min_eq_left h.le, max_eq_right h.le] using h;
         simpa [min_eq_right h.le, max_eq_left h.le] using h]
    have heq := sorted_pair_inj (p₁ := (min i j, max i j)) hmin_lt hp_lt (hpair.symm.trans hpeq)
    rwa [heq]

/-- `steffenComplex` is finite. -/
theorem steffenComplex_isFinite : steffenComplex.toPreAbstractSimplicialComplex.IsFinite :=
  PreAbstractSimplicialComplex.isFinite_of_finite _

private lemma reachable_of_chainP {G : SimpleGraph (Fin 9)} :
    ∀ {xs : List (Fin 9)}, (∀ p ∈ chainP xs, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [chainP])).reachable
    have ih := reachable_of_chainP (xs := b :: r) (fun p hp ↦ hch p (by simp [chainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma ncard_adj_eq_degB {C : PreAbstractSimplicialComplex (Fin 9)}
    {adj : Fin 9 → Fin 9 → Bool} (hAdj : ∀ u w, C.oneSkeleton.Adj u w ↔ adj u w = true)
    (u : Fin 9) : ({w : Fin 9 | C.oneSkeleton.Adj u w}).ncard = degB adj u := by
  have hset : {w : Fin 9 | C.oneSkeleton.Adj u w} =
      ↑(((List.finRange 9).filter (adj u)).toFinset) := by
    ext w
    simp only [Set.mem_ofPred_eq, hAdj, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and]
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _)]
  rfl

private lemma adj_steffenComplex (u w : Fin 9) :
    steffenComplex.oneSkeleton.Adj u w ↔ hasEdge u w = true := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_steffenComplex_iff]
  simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
    true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨t, ht, hu, hw⟩ ↦ ⟨t, ht, mem_triFin_iff_inTriBool.mp hu, mem_triFin_iff_inTriBool.mp hw⟩,
     fun ⟨t, ht, hu, hw⟩ ↦
       ⟨t, ht, mem_triFin_iff_inTriBool.mpr hu, mem_triFin_iff_inTriBool.mpr hw⟩⟩

private lemma link_steffenComplex_spec (v : Fin 9) :
    (steffenComplex.vertexLink v).IsPure 1 ∧
      (∀ u, u ∈ (steffenComplex.vertexLink v).vertices ↔ hasEdge v u = true) ∧
      (∀ u w, (steffenComplex.vertexLink v).oneSkeleton.Adj u w ↔ hasTri v u w = true) := by
  have hs : ∀ t ∈ steffenTriangleTuples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp steffen_tris_sorted t ht)
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ ?_,
    fun u ↦ by rw [AbstractSimplicialComplex.mem_vertices_vertexLink_iff, adj_steffenComplex],
    fun u w ↦ ?_⟩
  · obtain ⟨hρne, hvρ, hins⟩ := AbstractSimplicialComplex.mem_vertexLink_iff.mp hρ
    obtain ⟨_, t, ht, hsub⟩ := mem_steffenComplex_iff.mp hins
    have hvt : v ∈ triFin t := hsub (Finset.mem_insert_self v ρ)
    have hsub' : ρ ⊆ (triFin t).erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    exact ⟨(triFin t).erase v, AbstractSimplicialComplex.mem_vertexLink_iff.mpr
      ⟨hρne.mono hsub', Finset.notMem_erase _ _, mem_steffenComplex_iff.mpr
        ⟨Finset.insert_nonempty v _, t, ht, by
          change insert v ((triFin t).erase v) ⊆ triFin t
          rw [Finset.insert_erase hvt]⟩⟩,
      hsub', by rw [Finset.card_erase_of_mem hvt, sorted_card3 (hs t ht)]⟩
  · rw [AbstractSimplicialComplex.oneSkeleton_vertexLink_adj_iff, mem_steffenComplex_iff]
    simp only [hasTri, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
      true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨fun ⟨h1, h2, h3, t, ht, hv, hu, hw⟩ ↦
        ⟨⟨⟨h1, h2⟩, h3⟩, t, ht,
          ⟨mem_triFin_iff_inTriBool.mp hv, mem_triFin_iff_inTriBool.mp hu⟩,
          mem_triFin_iff_inTriBool.mp hw⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, t, ht, ⟨hv, hu⟩, hw⟩ ↦
        ⟨h1, h2, h3, t, ht,
          mem_triFin_iff_inTriBool.mpr hv, mem_triFin_iff_inTriBool.mpr hu,
          mem_triFin_iff_inTriBool.mpr hw⟩⟩

private def steffenLinkCycles : Fin 9 → List (Fin 9) :=
  ![[1, 2, 4, 5, 3], [0, 2, 6, 7, 3], [0, 1, 6, 8, 4], [0, 1, 7, 8, 5], [0, 2, 8, 5],
    [0, 4, 8, 3], [1, 2, 8, 7], [1, 6, 8, 3], [2, 4, 5, 3, 7, 6]]

private lemma steffen_links_bool :
    (List.finRange 9).all (fun v ↦
      (List.finRange 9).any (hasEdge v) &&
      (List.finRange 9).all (fun u ↦ !hasEdge v u ||
        (decide (u ∈ steffenLinkCycles v) && (degB (hasTri v) u == 2))) &&
      (chainP (steffenLinkCycles v)).all (fun p ↦ hasTri v p.1 p.2)) = true := by
  decide

private lemma steffen_connected_bool :
    let xs : List (Fin 9) := [0, 1, 2, 4, 5, 3, 7, 6, 8]
    (List.finRange 9).all (fun v ↦ decide (v ∈ xs)) &&
      (chainP xs).all (fun p ↦ hasEdge p.1 p.2) = true := by
  decide

private lemma steffenComplex_isLinkCycle (v : Fin 9) :
    (steffenComplex.vertexLink v).IsLinkCycle := by
  obtain ⟨hp, hV, hA⟩ := link_steffenComplex_spec v
  have hchk := List.all_eq_true.mp steffen_links_bool v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩ := hchk
  have hinfo : ∀ u ∈ (steffenComplex.vertexLink v).vertices,
      u ∈ steffenLinkCycles v ∧ degB (hasTri v) u = 2 := fun u hu ↦
    (hvu u (List.mem_finRange u)).elim
      (fun h0 ↦ absurd ((hV u).mp hu) (by rw [h0]; decide)) id
  exact PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hp,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨u₀, (hV u₀).mpr hu₀⟩,
     fun u hu w hw ↦ reachable_of_chainP (fun p hp' ↦ (hA p.1 p.2).mpr (hch p hp'))
       u (hinfo u hu).1 w (hinfo w hw).1,
     fun u hu ↦ (ncard_adj_eq_degB hA u).trans (hinfo u hu).2⟩

/-- `steffenComplex` is a closed combinatorial surface triangulation. -/
theorem steffenComplex_isClosedSurfaceTriangulation :
    steffenComplex.IsClosedSurfaceTriangulation := by
  have hconn : steffenComplex.oneSkeleton.Connected := by
    have hchk := steffen_connected_bool
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    exact ⟨fun u v ↦ reachable_of_chainP (fun p hp ↦ (adj_steffenComplex p.1 p.2).mpr (hchk.2 p hp))
      u (hchk.1 u (List.mem_finRange u)) v (hchk.1 v (List.mem_finRange v))⟩
  exact AbstractSimplicialComplex.isClosedSurfaceTriangulation_iff.mpr
    ⟨AbstractSimplicialComplex.isSurfaceTriangulation_iff.mpr
      ⟨inferInstance, hconn, fun v ↦ Or.inl (steffenComplex_isLinkCycle v)⟩,
     fun v ↦ AbstractSimplicialComplex.isInteriorVertex_iff.mpr (steffenComplex_isLinkCycle v)⟩

/-- `steffenComplex` is connected. -/
theorem steffenComplex_isConnected : steffenComplex.toPreAbstractSimplicialComplex.IsConnected :=
  steffenComplex_isClosedSurfaceTriangulation.isSurfaceTriangulation.isConnected

/-- `steffenComplex` is pure of dimension `2`. -/
theorem steffenComplex_isPure_two : steffenComplex.toPreAbstractSimplicialComplex.IsPure 2 :=
  steffenComplex_isClosedSurfaceTriangulation.isSurfaceTriangulation.isPure_two

/-- The combinatorial dimension of `steffenComplex` equals `2`. -/
theorem steffenComplex_dimension_eq_two : steffenComplex.dimension = 2 := by
  rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex]
  exact steffenComplex_isPure_two.dimension_eq steffenComplex_isConnected.ne_bot

private def posTriples : List (Fin 9 × Fin 9 × Fin 9) :=
  steffenOrientedFaces.flatMap fun f ↦ [(f 0, f 1, f 2), (f 1, f 2, f 0), (f 2, f 0, f 1)]

private def negTriples : List (Fin 9 × Fin 9 × Fin 9) :=
  steffenOrientedFaces.flatMap fun f ↦ [(f 1, f 0, f 2), (f 0, f 2, f 1), (f 2, f 1, f 0)]

private lemma pos_neg_disjoint_bool :
    posTriples.all (fun p ↦ !(p ∈ negTriples)) = true := by
  decide

private lemma dirEdges_nodup :
    (posTriples.map fun p : Fin 9 × Fin 9 × Fin 9 ↦ (p.1, p.2.1)).Nodup := by
  decide

private lemma steffen_tris_in_oriented_bool :
    steffenTriangleTuples.all (fun t ↦ decide (t ∈ posTriples ∨ t ∈ negTriples)) = true := by
  decide

private lemma swap12_pos_to_neg {a b c : Fin 9} (h : (a, b, c) ∈ posTriples) :
    (b, a, c) ∈ negTriples := by
  simp only [posTriples, negTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨f, hf, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨f, hf, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

private lemma swap23_pos_to_neg {a b c : Fin 9} (h : (a, b, c) ∈ posTriples) :
    (a, c, b) ∈ negTriples := by
  simp only [posTriples, negTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨f, hf, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨f, hf, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private lemma swap12_neg_to_pos {a b c : Fin 9} (h : (a, b, c) ∈ negTriples) :
    (b, a, c) ∈ posTriples := by
  simp only [posTriples, negTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨f, hf, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨f, hf, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

private lemma swap23_neg_to_pos {a b c : Fin 9} (h : (a, b, c) ∈ negTriples) :
    (a, c, b) ∈ posTriples := by
  simp only [posTriples, negTriples, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨f, hf, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨f, hf, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨f, hf, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private lemma mem_pos_or_neg_swap12 {a b c : Fin 9}
    (h : (a, b, c) ∈ posTriples ∨ (a, b, c) ∈ negTriples) :
    (b, a, c) ∈ posTriples ∨ (b, a, c) ∈ negTriples :=
  h.elim (fun hp ↦ Or.inr (swap12_pos_to_neg hp)) (fun hn ↦ Or.inl (swap12_neg_to_pos hn))

private lemma mem_pos_or_neg_swap23 {a b c : Fin 9}
    (h : (a, b, c) ∈ posTriples ∨ (a, b, c) ∈ negTriples) :
    (a, c, b) ∈ posTriples ∨ (a, c, b) ∈ negTriples :=
  h.elim (fun hp ↦ Or.inr (swap23_pos_to_neg hp)) (fun hn ↦ Or.inl (swap23_neg_to_pos hn))

private lemma mem_pos_or_neg_of_mem_steffenComplex {a b c : Fin 9}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hm : ({a, b, c} : Finset (Fin 9)) ∈ steffenComplex) :
    (a, b, c) ∈ posTriples ∨ (a, b, c) ∈ negTriples := by
  obtain ⟨t, ht, heq⟩ := (mem_steffenComplex_card_three_iff {a, b, c}).mp
    ⟨hm, card_triple hab hac hbc⟩
  have htor : (t.1, t.2.1, t.2.2) ∈ posTriples ∨ (t.1, t.2.1, t.2.2) ∈ negTriples :=
    of_decide_eq_true (List.all_eq_true.mp steffen_tris_in_oriented_bool t ht)
  have mem_t : ∀ x, x ∈ ({a, b, c} : Finset (Fin 9)) → x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro x hx
    rw [heq] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases mem_t a (by simp) with rfl | rfl | rfl <;>
    rcases mem_t b (by simp) with h1 | h1 | h1 <;>
    rcases mem_t c (by simp) with h2 | h2 | h2
  all_goals first
    | exact absurd h1.symm hab
    | exact absurd h2.symm hac
    | exact absurd (h1.trans h2.symm) hbc
    | (subst h1; subst h2; first
      | exact htor
      | exact mem_pos_or_neg_swap12 htor
      | exact mem_pos_or_neg_swap23 htor
      | exact mem_pos_or_neg_swap23 (mem_pos_or_neg_swap12 htor)
      | exact mem_pos_or_neg_swap12 (mem_pos_or_neg_swap23 htor)
      | exact mem_pos_or_neg_swap12 (mem_pos_or_neg_swap23 (mem_pos_or_neg_swap12 htor)))

private lemma inj_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact ih h.2 a ha' b hb' hab

/-- `steffenComplex` is combinatorially orientable in dimension `2`. -/
theorem steffenComplex_isCombinatoriallyOrientable :
    steffenComplex.IsCombinatoriallyOrientable := by
  let o : Fin 9 → Fin 9 → Fin 9 → Bool := fun a b c ↦ decide ((a, b, c) ∈ posTriples)
  have hdisj : ∀ a b c : Fin 9, (a, b, c) ∈ posTriples → (a, b, c) ∉ negTriples :=
    fun a b c hp hn ↦ by
      have h := List.all_eq_true.mp pos_neg_disjoint_bool (a, b, c) hp
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h hn
  have hinj : ∀ p₁ ∈ posTriples, ∀ p₂ ∈ posTriples,
      (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1) → p₁ = p₂ :=
    inj_of_nodup_map dirEdges_nodup
  refine AbstractSimplicialComplex.isCombinatoriallyOrientable_iff_finset.mpr
    ⟨o, fun a b c hab hbc hac hm ↦ ?_, fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ ?_⟩
  · rcases mem_pos_or_neg_of_mem_steffenComplex hab hbc hac hm with hp | hn
    · have h12 : (b, a, c) ∉ posTriples := fun h' ↦ hdisj _ _ _ h' (swap12_pos_to_neg hp)
      have h23 : (a, c, b) ∉ posTriples := fun h' ↦ hdisj _ _ _ h' (swap23_pos_to_neg hp)
      simp [o, hp, h12, h23]
    · have hp0 : (a, b, c) ∉ posTriples := fun h' ↦ hdisj _ _ _ h' hn
      simp [o, hp0, swap12_neg_to_pos hn, swap23_neg_to_pos hn]
  · intro heq
    have hc := mem_pos_or_neg_of_mem_steffenComplex hab hbc hac h1
    have hd := mem_pos_or_neg_of_mem_steffenComplex hab hbd had h2
    by_cases hpc : (a, b, c) ∈ posTriples
    · have hpd : (a, b, d) ∈ posTriples := by
        simpa [o, hpc, decide_eq_true_eq] using heq.symm
      have hpeq := hinj (a, b, c) hpc (a, b, d) hpd rfl
      exact hcd (congrArg (fun p ↦ p.2.2) hpeq)
    · have hpd : (a, b, d) ∉ posTriples := by
        simpa [o, hpc, decide_eq_true_eq] using heq
      have hnc : (a, b, c) ∈ negTriples := hc.resolve_left hpc
      have hnd : (a, b, d) ∈ negTriples := hd.resolve_left hpd
      have hpeq := hinj (b, a, c) (swap12_neg_to_pos hnc) (b, a, d) (swap12_neg_to_pos hnd) rfl
      exact hcd (congrArg (fun p ↦ p.2.2) hpeq)

/-- `steffenComplex` has `9` vertices ($0$-simplices). -/
theorem steffenComplex_faceCount_zero : steffenComplex.faceCount 0 = 9 := by
  rw [AbstractSimplicialComplex.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `steffenComplex` has `21` edges ($1$-simplices). -/
theorem steffenComplex_faceCount_one : steffenComplex.faceCount 1 = 21 := by
  have hnodup : steffenEdgePairs.Nodup := by decide
  have heq : {σ : Finset (Fin 9) |
      σ ∈ steffenComplex.toPreAbstractSimplicialComplex ∧ σ.card = 2} =
      ↑((steffenEdgePairs.map fun p ↦ ({p.1, p.2} : Finset (Fin 9))).toFinset) := by
    ext σ
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_steffenComplex_card_two_iff, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  · rfl
  · exact hnodup.map_on fun p₁ hp₁ p₂ hp₂ h ↦
      sorted_pair_inj (steffenEdgePairs_lt hp₁) (steffenEdgePairs_lt hp₂) h

/-- `steffenComplex` has `14` triangles ($2$-simplices). -/
theorem steffenComplex_faceCount_two : steffenComplex.faceCount 2 = 14 := by
  have hnodup : steffenTriangleTuples.Nodup := by decide
  have hlt : ∀ t ∈ steffenTriangleTuples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp steffen_tris_sorted t ht)
  have heq : {σ : Finset (Fin 9) |
      σ ∈ steffenComplex.toPreAbstractSimplicialComplex ∧ σ.card = 3} =
      ↑((steffenTriangleTuples.map triFin).toFinset) := by
    ext σ
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_steffenComplex_card_three_iff, Finset.mem_coe, List.mem_toFinset, List.mem_map, triFin]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  · rfl
  · exact hnodup.map_on fun t₁ ht₁ t₂ ht₂ h ↦ sorted_triFin_inj (hlt t₁ ht₁) (hlt t₂ ht₂) h

/-- The combinatorial Euler characteristic of `steffenComplex` equals `9 - 21 + 14 = 2`. -/
theorem steffenComplex_eulerChar_eq_two : steffenComplex.eulerChar = 2 := by
  rw [steffenComplex_isClosedSurfaceTriangulation.isSurfaceTriangulation.eulerChar_eq,
    steffenComplex_faceCount_zero, steffenComplex_faceCount_one, steffenComplex_faceCount_two]
  norm_num

/-- `steffenComplex` is a combinatorial $2$-sphere triangulation. -/
theorem steffenComplex_isSphereTriangulation : steffenComplex.IsSphereTriangulation :=
  AbstractSimplicialComplex.isSphereTriangulation_iff.mpr
    ⟨steffenComplex_isClosedSurfaceTriangulation,
     steffenComplex_isCombinatoriallyOrientable,
     steffenComplex_eulerChar_eq_two⟩

/-- The oriented face list `steffenOrientedFaces` satisfies
`EuclideanGeometry.IsClosedTriSurface`. -/
theorem isClosedTriSurface_steffenOrientedFaces :
    EuclideanGeometry.IsClosedTriSurface steffenOrientedFaces := by
  rw [EuclideanGeometry.isClosedTriSurface_iff]
  decide

end

end SteffenPolyhedron
