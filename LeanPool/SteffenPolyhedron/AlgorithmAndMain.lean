/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/AlgorithmAndMain.lean`.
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

public import LeanPool.SteffenPolyhedron.IntersectionLemmas

/-!
# Self-Intersection Detection Algorithm and Embeddedness of $S_0$ (`arXiv:2508.02392`)

Formalization of the Section 3 edge-triangle search algorithm (`<1>`–`<9>`), integer-scaled
interval certification (`tetDet3Iv`, `classifyEdgeTriIv`), and the Section 4 Main Theorem proving
that Steffen's polyhedron $S_0$ (`steffenPolyhedron`) is embedded in $\mathbb{R}^3$.

## Main declarations

- `SteffenPolyhedron.EdgeTriStatus`,
  `SteffenPolyhedron.inTriBool`,
  `SteffenPolyhedron.otherTwoVerts`,
  `SteffenPolyhedron.evalAlgorithmPair`,
  `SteffenPolyhedron.evalAlgorithmPair_def`,
  `SteffenPolyhedron.realSign`,
  `SteffenPolyhedron.classifyEdgeTriExact`,
  `SteffenPolyhedron.classifyEdgeTriExact_def`:
  Steps `<1>`–`<7>` of the Section 3 edge-triangle self-intersection algorithm.
- `SteffenPolyhedron.isEmbeddedPolyhedron_of_algorithm_clean_sgn`,
  `SteffenPolyhedron.isEmbeddedPolyhedron_of_algorithm_clean`,
  `SteffenPolyhedron.nonempty_inter_of_intersectBeta_sgn`,
  `SteffenPolyhedron.not_isEmbeddedPolyhedron_of_intersectBeta`:
  soundness of empty `out1`/`out2` for embeddedness and `.intersectBeta` witness soundness.
- `SteffenPolyhedron.ivAdd`, `SteffenPolyhedron.ivAdd_def`,
  `SteffenPolyhedron.ivSub`, `SteffenPolyhedron.ivSub_def`,
  `SteffenPolyhedron.ivMul`, `SteffenPolyhedron.ivMul_def`,
  `SteffenPolyhedron.tetDet3Iv`,
  `SteffenPolyhedron.tetDet3Iv_def`, `SteffenPolyhedron.ivSign`,
  `SteffenPolyhedron.classifyEdgeTriIv`,
  `SteffenPolyhedron.classifyEdgeTriIv_def`,
  `SteffenPolyhedron.isEmbeddedPolyhedron_of_iv_clean`,
  `SteffenPolyhedron.nonempty_inter_of_iv_intersectBeta`:
  verified integer-scaled interval determinant arithmetic and classification criteria.
- `SteffenPolyhedron.steffenPolyhedron_isEmbedded`:
  Main Theorem (Section 4), proving `steffenComplex.IsEmbeddedPolyhedron steffenPolyhedron`.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - Section 3 algorithm (`<1>`–`<9>`): `EdgeTriStatus`, `evalAlgorithmPair`,
    `classifyEdgeTriExact`, `isEmbeddedPolyhedron_of_algorithm_clean`,
    `not_isEmbeddedPolyhedron_of_intersectBeta`.
  - `\label{sec4}` Theorem: `steffenPolyhedron_isEmbedded`.

## Formalization Notes

None for the statements formalized here; see `README.md#formalization-notes`.
-/

namespace SteffenPolyhedron

@[expose] public section

/-! ### Section 3 Edge-Triangle Classification Algorithm -/

/-- Outcome of the Section 3 edge-triangle test on a pair `(δ, Δ)`. -/
inductive EdgeTriStatus
  | subset
  | sharedVertexOk
  | disjointAlpha
  | disjointGamma
  | intersectBeta
  | undecided
  deriving DecidableEq, Repr

/-- Boolean membership of vertex `x : Fin 9` in triangle triple `t : Fin 9 × Fin 9 × Fin 9`. -/
def inTriBool (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) : Bool :=
  x == t.1 || x == t.2.1 || x == t.2.2

/-- The remaining two vertices of triangle `t` besides vertex `u`. -/
def otherTwoVerts (u : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) : Fin 9 × Fin 9 :=
  if u == t.1 then (t.2.1, t.2.2)
  else if u == t.2.1 then (t.1, t.2.2)
  else (t.1, t.2.1)

/-- Generic sign-based implementation of Steps `<1>`–`<7>` of the Section 3 algorithm for a pair
`(δ, Δ)` given a signed tetrahedral-determinant function
`sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ`. -/
def evalAlgorithmPair (sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ)
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) : EdgeTriStatus :=
  if inTriBool δ.1 Δ && inTriBool δ.2 Δ then
    EdgeTriStatus.subset
  else if inTriBool δ.1 Δ then
    let y := otherTwoVerts δ.1 Δ
    if sgn δ.1 y.1 y.2 δ.2 == 0 then EdgeTriStatus.undecided else EdgeTriStatus.sharedVertexOk
  else if inTriBool δ.2 Δ then
    let y := otherTwoVerts δ.2 Δ
    if sgn δ.2 y.1 y.2 δ.1 == 0 then EdgeTriStatus.undecided else EdgeTriStatus.sharedVertexOk
  else
    let g1 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.1
    let g2 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.2
    if (g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1) then
      EdgeTriStatus.disjointAlpha
    else if (g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1) then
      let c1 := sgn δ.1 δ.2 Δ.2.1 Δ.2.2
      let c2 := sgn δ.1 δ.2 Δ.2.2 Δ.1
      let c3 := sgn δ.1 δ.2 Δ.1 Δ.2.1
      if c1 == 0 || c2 == 0 || c3 == 0 then
        EdgeTriStatus.undecided
      else if (c1 == 1 && c2 == 1 && c3 == 1) || (c1 == -1 && c2 == -1 && c3 == -1) then
        EdgeTriStatus.intersectBeta
      else
        EdgeTriStatus.disjointGamma
    else
      EdgeTriStatus.undecided

/-- Definitional equation for `SteffenPolyhedron.evalAlgorithmPair`. -/
theorem evalAlgorithmPair_def (sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ)
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) :
    evalAlgorithmPair sgn δ Δ =
      if inTriBool δ.1 Δ && inTriBool δ.2 Δ then
        EdgeTriStatus.subset
      else if inTriBool δ.1 Δ then
        let y := otherTwoVerts δ.1 Δ
        if sgn δ.1 y.1 y.2 δ.2 == 0 then EdgeTriStatus.undecided else EdgeTriStatus.sharedVertexOk
      else if inTriBool δ.2 Δ then
        let y := otherTwoVerts δ.2 Δ
        if sgn δ.2 y.1 y.2 δ.1 == 0 then EdgeTriStatus.undecided else EdgeTriStatus.sharedVertexOk
      else
        let g1 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.1
        let g2 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.2
        if (g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1) then
          EdgeTriStatus.disjointAlpha
        else if (g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1) then
          let c1 := sgn δ.1 δ.2 Δ.2.1 Δ.2.2
          let c2 := sgn δ.1 δ.2 Δ.2.2 Δ.1
          let c3 := sgn δ.1 δ.2 Δ.1 Δ.2.1
          if c1 == 0 || c2 == 0 || c3 == 0 then
            EdgeTriStatus.undecided
          else if (c1 == 1 && c2 == 1 && c3 == 1) || (c1 == -1 && c2 == -1 && c3 == -1) then
            EdgeTriStatus.intersectBeta
          else
            EdgeTriStatus.disjointGamma
        else
          EdgeTriStatus.undecided := rfl

/-- Exact ternary sign (`1`, `-1`, or `0`) of a real number `x : ℝ`. -/
noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Exact symbolic classifier implementing Steps `<1>`–`<7>` of Section 3 on real vertex
positions `v : Fin 9 → ℝ³`. -/
noncomputable def classifyEdgeTriExact (v : Fin 9 → EuclideanSpace ℝ (Fin 3))
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) : EdgeTriStatus :=
  evalAlgorithmPair (fun i j k l ↦ realSign (tetDet3 (v i) (v j) (v k) (v l))) δ Δ

/-- Definitional equation for `SteffenPolyhedron.classifyEdgeTriExact`. -/
theorem classifyEdgeTriExact_def (v : Fin 9 → EuclideanSpace ℝ (Fin 3))
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) :
    classifyEdgeTriExact v δ Δ =
      evalAlgorithmPair (fun i j k l ↦ realSign (tetDet3 (v i) (v j) (v k) (v l))) δ Δ := rfl

private lemma inTriBool_iff (x : Fin 9) (t : Fin 9 × Fin 9 × Fin 9) :
    inTriBool x t = true ↔ x ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin 9)) := by
  simp [inTriBool, Finset.mem_insert, Finset.mem_singleton, or_assoc]

private lemma otherTwoVerts_triple {u : Fin 9} {t : Fin 9 × Fin 9 × Fin 9}
    (hu : inTriBool u t = true) :
    ({u, (otherTwoVerts u t).1, (otherTwoVerts u t).2} : Finset (Fin 9)) =
      {t.1, t.2.1, t.2.2} := by
  rw [inTriBool_iff] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  dsimp [otherTwoVerts]
  rcases eq_or_ne u t.1 with rfl | h1
  · simp
  · rcases eq_or_ne u t.2.1 with rfl | h2
    · simp only [beq_iff_eq, h1, ↓reduceIte, ↓reduceIte]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have h3 : u = t.2.2 := by tauto
      subst h3
      simp only [beq_iff_eq, h1, h2, ↓reduceIte]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

private lemma mem_steffenComplex_pair_of_mem {δ : Fin 9 × Fin 9} (hδ : δ ∈ steffenEdgePairs) :
    ({δ.1, δ.2} : Finset (Fin 9)) ∈ steffenComplex :=
  ((mem_steffenComplex_card_two_iff {δ.1, δ.2}).mpr ⟨δ, hδ, rfl⟩).1

private lemma mem_steffenComplex_triple_of_mem {Δ : Fin 9 × Fin 9 × Fin 9}
    (hΔ : Δ ∈ steffenTriangleTuples) :
    ({Δ.1, Δ.2.1, Δ.2.2} : Finset (Fin 9)) ∈ steffenComplex :=
  ((mem_steffenComplex_card_three_iff {Δ.1, Δ.2.1, Δ.2.2}).mpr ⟨Δ, hΔ, rfl⟩).1

private lemma evalAlgorithmPair_sound_pair {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    {sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ}
    (hsgn : ∀ a b c d : Fin 9,
      (sgn a b c d = 1 → 0 < tetDet3 (v a) (v b) (v c) (v d)) ∧
      (sgn a b c d = -1 → tetDet3 (v a) (v b) (v c) (v d) < 0) ∧
      (sgn a b c d = 0 ∨ sgn a b c d = 1 ∨ sgn a b c d = -1))
    {δ : Fin 9 × Fin 9} (hδ : δ ∈ steffenEdgePairs)
    {Δ : Fin 9 × Fin 9 × Fin 9} (hΔ : Δ ∈ steffenTriangleTuples)
    (hok : evalAlgorithmPair sgn δ Δ ≠ EdgeTriStatus.undecided ∧
      evalAlgorithmPair sgn δ Δ ≠ EdgeTriStatus.intersectBeta) :
    ∀ u₁ ∈ steffenComplex.simplexSet {δ.1, δ.2},
      ∀ u₂ ∈ steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2},
        steffenComplex.polyhedralMap v u₁ = steffenComplex.polyhedralMap v u₂ → u₁ = u₂ := by
  intro u₁ hu₁ u₂ hu₂ heq
  have haff := (steffenComplex.isPolyhedron_polyhedralMap_iff v).mp hpoly
  have hmδ := mem_steffenComplex_pair_of_mem hδ
  have hmΔ := mem_steffenComplex_triple_of_mem hΔ
  have hsgn_ne : ∀ a b c d, sgn a b c d ≠ 0 → tetDet3 (v a) (v b) (v c) (v d) ≠ 0 := by
    intro a b c d hne
    rcases (hsgn a b c d).2.2 with h0 | h1 | hm1
    · exact absurd h0 hne
    · exact ((hsgn a b c d).1 h1).ne'
    · exact ((hsgn a b c d).2.1 hm1).ne
  have hpair_eq (a b : Fin 9) : ({a, b} : Finset (Fin 9)) = {b, a} := Finset.pair_comm a b
  rw [evalAlgorithmPair_def] at hok
  cases ha : inTriBool δ.1 Δ
  · cases hb : inTriBool δ.2 Δ
    · simp only [ha, hb, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hok
      set g1 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.1
      set g2 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.2
      have hdisj : Disjoint
          (steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {δ.1, δ.2})
          (steffenComplex.polyhedralMap v ''
            steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2}) := by
        by_cases hα : ((g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1)) = true
        · have hpos : 0 < tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.1) *
              tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.2) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hα
            rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mul_pos ((hsgn _ _ _ _).1 h1) ((hsgn _ _ _ _).1 h2)
            · exact mul_pos_of_neg_of_neg ((hsgn _ _ _ _).2.1 h1) ((hsgn _ _ _ _).2.1 h2)
          exact lemma2_alpha_paper steffenComplex hpoly hmδ hmΔ
            (by simpa only [steffenComplex.polyhedralMap_vertex] using hpos)
        · have hα' : ((g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1)) = false :=
            Bool.eq_false_iff.mpr hα
          simp only [hα', Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hopp : ((g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1)) = true
          · simp only [hopp, ↓reduceIte] at hok
            set c1 := sgn δ.1 δ.2 Δ.2.1 Δ.2.2
            set c2 := sgn δ.1 δ.2 Δ.2.2 Δ.1
            set c3 := sgn δ.1 δ.2 Δ.1 Δ.2.1
            have hc0 : (c1 == 0 || c2 == 0 || c3 == 0) = false := by
              by_contra hc
              have hc' : (c1 == 0 || c2 == 0 || c3 == 0) = true :=
                Bool.eq_true_of_not_eq_false hc
              simp [hc'] at hok
            simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hok
            have hsame_false : ((c1 == 1 && c2 == 1 && c3 == 1) ||
                (c1 == -1 && c2 == -1 && c3 == -1)) = false := by
              by_contra hs
              have hs' : ((c1 == 1 && c2 == 1 && c3 == 1) ||
                  (c1 == -1 && c2 == -1 && c3 == -1)) = true := Bool.eq_true_of_not_eq_false hs
              simp [hs'] at hok
            have hneg : tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.1) *
                tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.2) < 0 := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hopp
              rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact mul_neg_of_pos_of_neg ((hsgn _ _ _ _).1 h1) ((hsgn _ _ _ _).2.1 h2)
              · exact mul_neg_of_neg_of_pos ((hsgn _ _ _ _).2.1 h1) ((hsgn _ _ _ _).1 h2)
            have hc1_ne : c1 ≠ 0 := by intro h0; simp [h0] at hc0
            have hc2_ne : c2 ≠ 0 := by intro h0; simp [h0] at hc0
            have hc3_ne : c3 ≠ 0 := by intro h0; simp [h0] at hc0
            have hnot_pos : ¬ (0 < tetDet3 (v δ.1) (v δ.2) (v Δ.2.1) (v Δ.2.2) ∧
                0 < tetDet3 (v δ.1) (v δ.2) (v Δ.2.2) (v Δ.1) ∧
                0 < tetDet3 (v δ.1) (v δ.2) (v Δ.1) (v Δ.2.1)) := by
              rintro ⟨p1, p2, p3⟩
              have e1 : c1 = 1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc1_ne
                · exact h
                · exact absurd p1 (not_lt.mpr ((hsgn _ _ _ _).2.1 h).le)
              have e2 : c2 = 1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc2_ne
                · exact h
                · exact absurd p2 (not_lt.mpr ((hsgn _ _ _ _).2.1 h).le)
              have e3 : c3 = 1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc3_ne
                · exact h
                · exact absurd p3 (not_lt.mpr ((hsgn _ _ _ _).2.1 h).le)
              simp [e1, e2, e3] at hsame_false
            have hnot_neg : ¬ (tetDet3 (v δ.1) (v δ.2) (v Δ.2.1) (v Δ.2.2) < 0 ∧
                tetDet3 (v δ.1) (v δ.2) (v Δ.2.2) (v Δ.1) < 0 ∧
                tetDet3 (v δ.1) (v δ.2) (v Δ.1) (v Δ.2.1) < 0) := by
              rintro ⟨n1, n2, n3⟩
              have e1 : c1 = -1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc1_ne
                · exact absurd n1 (not_lt.mpr ((hsgn _ _ _ _).1 h).le)
                · exact h
              have e2 : c2 = -1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc2_ne
                · exact absurd n2 (not_lt.mpr ((hsgn _ _ _ _).1 h).le)
                · exact h
              have e3 : c3 = -1 := by
                rcases (hsgn _ _ _ _).2.2 with h | h | h
                · exact absurd h hc3_ne
                · exact absurd n3 (not_lt.mpr ((hsgn _ _ _ _).1 h).le)
                · exact h
              simp [e1, e2, e3] at hsame_false
            exact lemma2_gamma_paper steffenComplex hpoly hmδ hmΔ
              (by simpa only [steffenComplex.polyhedralMap_vertex] using hneg)
              (by simpa only [steffenComplex.polyhedralMap_vertex] using hsgn_ne _ _ _ _ hc1_ne)
              (by simpa only [steffenComplex.polyhedralMap_vertex] using hsgn_ne _ _ _ _ hc2_ne)
              (by simpa only [steffenComplex.polyhedralMap_vertex] using hsgn_ne _ _ _ _ hc3_ne)
              (by simpa only [steffenComplex.polyhedralMap_vertex] using
                not_or.mpr ⟨hnot_pos, hnot_neg⟩)
          · have hopp' : ((g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1)) = false :=
              Bool.eq_false_iff.mpr hopp
            simp [hopp'] at hok
      exfalso
      exact Set.disjoint_left.mp hdisj (Set.mem_image_of_mem _ hu₁)
        (by rw [heq]; exact Set.mem_image_of_mem _ hu₂)
    · simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
      have hne0 : sgn δ.2 (otherTwoVerts δ.2 Δ).1 (otherTwoVerts δ.2 Δ).2 δ.1 ≠ 0 := by
        intro h0
        simp [h0] at hok
      have htr := otherTwoVerts_triple hb
      have hmδ' : ({δ.2, δ.1} : Finset (Fin 9)) ∈ steffenComplex := by
        rw [hpair_eq δ.2 δ.1]; exact hmδ
      have hmΔ' : ({δ.2, (otherTwoVerts δ.2 Δ).1, (otherTwoVerts δ.2 Δ).2} :
          Finset (Fin 9)) ∈ steffenComplex := by
        rw [htr]; exact hmΔ
      have hu₁' : u₁ ∈ steffenComplex.simplexSet {δ.2, δ.1} := by
        rw [hpair_eq δ.2 δ.1]; exact hu₁
      have hu₂' : u₂ ∈ steffenComplex.simplexSet
          {δ.2, (otherTwoVerts δ.2 Δ).1, (otherTwoVerts δ.2 Δ).2} := by
        rw [htr]; exact hu₂
      exact shared_vertex_disjoint_of_tetDet3_ne_zero steffenComplex hmδ' hmΔ'
        (haff _ hmδ') (haff _ hmΔ') (hsgn_ne _ _ _ _ hne0) u₁ hu₁' u₂ hu₂' heq
  · cases hb : inTriBool δ.2 Δ
    · simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hok
      have hne0 : sgn δ.1 (otherTwoVerts δ.1 Δ).1 (otherTwoVerts δ.1 Δ).2 δ.2 ≠ 0 := by
        intro h0
        simp [h0] at hok
      have htr := otherTwoVerts_triple ha
      have hmΔ' : ({δ.1, (otherTwoVerts δ.1 Δ).1, (otherTwoVerts δ.1 Δ).2} :
          Finset (Fin 9)) ∈ steffenComplex := by
        rw [htr]; exact hmΔ
      have hu₂' : u₂ ∈ steffenComplex.simplexSet
          {δ.1, (otherTwoVerts δ.1 Δ).1, (otherTwoVerts δ.1 Δ).2} := by
        rw [htr]; exact hu₂
      exact shared_vertex_disjoint_of_tetDet3_ne_zero steffenComplex hmδ hmΔ'
        (haff _ hmδ) (haff _ hmΔ') (hsgn_ne _ _ _ _ hne0) u₁ hu₁ u₂ hu₂' heq
    · have hsub : ({δ.1, δ.2} : Finset (Fin 9)) ⊆ {Δ.1, Δ.2.1, Δ.2.2} := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨(inTriBool_iff _ _).mp ha, (inTriBool_iff _ _).mp hb⟩
      have hu₁' : u₁ ∈ steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2} := by
        rw [steffenComplex.mem_simplexSet_iff] at hu₁ ⊢
        exact Set.Subset.trans hu₁ (Finset.coe_subset.mpr hsub)
      exact steffenComplex.injOn_polyhedralMap_simplexSet (haff _ hmΔ) hu₁' hu₂ heq

private lemma realSign_sound (v : Fin 9 → EuclideanSpace ℝ (Fin 3)) (a b c d : Fin 9) :
    (realSign (tetDet3 (v a) (v b) (v c) (v d)) = 1 →
      0 < tetDet3 (v a) (v b) (v c) (v d)) ∧
    (realSign (tetDet3 (v a) (v b) (v c) (v d)) = -1 →
      tetDet3 (v a) (v b) (v c) (v d) < 0) ∧
    (realSign (tetDet3 (v a) (v b) (v c) (v d)) = 0 ∨
      realSign (tetDet3 (v a) (v b) (v c) (v d)) = 1 ∨
      realSign (tetDet3 (v a) (v b) (v c) (v d)) = -1) := by
  dsimp [realSign]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · by_cases hp : 0 < tetDet3 (v a) (v b) (v c) (v d)
    · exact hp
    · by_cases hn : tetDet3 (v a) (v b) (v c) (v d) < 0 <;> simp [hp, hn] at h
  · by_cases hp : 0 < tetDet3 (v a) (v b) (v c) (v d)
    · simp [hp] at h
    · by_cases hn : tetDet3 (v a) (v b) (v c) (v d) < 0
      · exact hn
      · simp [hp, hn] at h
  · split_ifs <;> simp

/-- Soundness of the Section 3 algorithm for any vertex placement `v : Fin 9 → ℝ³`: if `P_K(v)` is
a polyhedron and every `(δ, Δ)` pair satisfies `evalAlgorithmPair sgn δ Δ ∉ {.undecided,
.intersectBeta}` for a sound determinant sign function `sgn`, then `P_K(v)` is an embedded
polyhedron. -/
theorem isEmbeddedPolyhedron_of_algorithm_clean_sgn {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    {sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ}
    (hsgn : ∀ a b c d : Fin 9,
      (sgn a b c d = 1 → 0 < tetDet3 (v a) (v b) (v c) (v d)) ∧
      (sgn a b c d = -1 → tetDet3 (v a) (v b) (v c) (v d) < 0) ∧
      (sgn a b c d = 0 ∨ sgn a b c d = 1 ∨ sgn a b c d = -1))
    (hall : ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      evalAlgorithmPair sgn δ Δ ≠ EdgeTriStatus.undecided ∧
      evalAlgorithmPair sgn δ Δ ≠ EdgeTriStatus.intersectBeta) :
    steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) := by
  refine ⟨hpoly, ?_⟩
  by_contra hnot
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hc₁, hc₂, _, u₁, hu₁, u₂, hu₂, hne, heq⟩ :=
    (not_injective_iff_edge_triangle_of_isPure_two steffenComplex
      steffenComplex_isPure_two hpoly).mp hnot
  obtain ⟨δ, hδ, heqδ⟩ := (mem_steffenComplex_card_two_iff σ₁).mp ⟨hσ₁, hc₁⟩
  obtain ⟨Δ, hΔ, heqΔ⟩ := (mem_steffenComplex_card_three_iff σ₂).mp ⟨hσ₂, hc₂⟩
  rw [heqδ] at hu₁
  rw [heqΔ] at hu₂
  exact hne (evalAlgorithmPair_sound_pair hpoly hsgn hδ hΔ (hall δ hδ Δ hΔ) u₁ hu₁ u₂ hu₂ heq)

/-- Exact-classifier specialization of `isEmbeddedPolyhedron_of_algorithm_clean_sgn`: when
`classifyEdgeTriExact v` produces empty `out1` (no `.undecided`) and empty `out2` (no
`.intersectBeta`), `steffenComplex.polyhedralMap v` is an embedded polyhedron. -/
theorem isEmbeddedPolyhedron_of_algorithm_clean {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    (hall : ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      classifyEdgeTriExact v δ Δ ≠ EdgeTriStatus.undecided ∧
      classifyEdgeTriExact v δ Δ ≠ EdgeTriStatus.intersectBeta) :
    steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) :=
  isEmbeddedPolyhedron_of_algorithm_clean_sgn hpoly (realSign_sound v) hall

/-- Intersection soundness of `evalAlgorithmPair`: whenever `evalAlgorithmPair sgn δ Δ =
.intersectBeta` for a sound sign function `sgn`, the edge `f(Δ_δ)` and face `f(Δ_Δ)` intersect
non-trivially (`¬ IsEmbeddedPolyhedron (P_K(v))`). -/
theorem nonempty_inter_of_intersectBeta_sgn {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    {sgn : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ}
    (hsgn : ∀ a b c d : Fin 9,
      (sgn a b c d = 1 → 0 < tetDet3 (v a) (v b) (v c) (v d)) ∧
      (sgn a b c d = -1 → tetDet3 (v a) (v b) (v c) (v d) < 0) ∧
      (sgn a b c d = 0 ∨ sgn a b c d = 1 ∨ sgn a b c d = -1))
    {δ : Fin 9 × Fin 9} (hδ : δ ∈ steffenEdgePairs)
    {Δ : Fin 9 × Fin 9 × Fin 9} (hΔ : Δ ∈ steffenTriangleTuples)
    (hbeta : evalAlgorithmPair sgn δ Δ = EdgeTriStatus.intersectBeta) :
    (steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {δ.1, δ.2} ∩
      steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2}).Nonempty ∧
      ¬ steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) := by
  have hmδ := mem_steffenComplex_pair_of_mem hδ
  have hmΔ := mem_steffenComplex_triple_of_mem hΔ
  rw [evalAlgorithmPair_def] at hbeta
  have ha : inTriBool δ.1 Δ = false := by
    by_contra h
    have ha' : inTriBool δ.1 Δ = true := Bool.eq_true_of_not_eq_false h
    simp only [ha', Bool.true_and] at hbeta
    split_ifs at hbeta
  have hb : inTriBool δ.2 Δ = false := by
    by_contra h
    have hb' : inTriBool δ.2 Δ = true := Bool.eq_true_of_not_eq_false h
    simp only [ha, hb', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbeta
    split_ifs at hbeta
  simp only [ha, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbeta
  set g1 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.1
  set g2 := sgn Δ.1 Δ.2.1 Δ.2.2 δ.2
  have hα : ((g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1)) = false := by
    by_contra h
    have h' : ((g1 == 1 && g2 == 1) || (g1 == -1 && g2 == -1)) = true :=
      Bool.eq_true_of_not_eq_false h
    simp [h'] at hbeta
  simp only [hα, Bool.false_eq_true, ↓reduceIte] at hbeta
  have hopp : ((g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1)) = true := by
    by_contra h
    have h' : ((g1 == 1 && g2 == -1) || (g1 == -1 && g2 == 1)) = false := Bool.eq_false_iff.mpr h
    simp [h'] at hbeta
  simp only [hopp, ↓reduceIte] at hbeta
  set c1 := sgn δ.1 δ.2 Δ.2.1 Δ.2.2
  set c2 := sgn δ.1 δ.2 Δ.2.2 Δ.1
  set c3 := sgn δ.1 δ.2 Δ.1 Δ.2.1
  have hc0 : (c1 == 0 || c2 == 0 || c3 == 0) = false := by
    by_contra h
    have h' : (c1 == 0 || c2 == 0 || c3 == 0) = true := Bool.eq_true_of_not_eq_false h
    simp [h'] at hbeta
  simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hbeta
  have hsame : ((c1 == 1 && c2 == 1 && c3 == 1) ||
      (c1 == -1 && c2 == -1 && c3 == -1)) = true := by
    by_contra h
    have h' : ((c1 == 1 && c2 == 1 && c3 == 1) ||
        (c1 == -1 && c2 == -1 && c3 == -1)) = false := Bool.eq_false_iff.mpr h
    simp [h'] at hbeta
  have hneg : tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.1) *
      tetDet3 (v Δ.1) (v Δ.2.1) (v Δ.2.2) (v δ.2) < 0 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hopp
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg ((hsgn _ _ _ _).1 h1) ((hsgn _ _ _ _).2.1 h2)
    · exact mul_neg_of_neg_of_pos ((hsgn _ _ _ _).2.1 h1) ((hsgn _ _ _ _).1 h2)
  have hsame_r :
      (0 < tetDet3 (v δ.1) (v δ.2) (v Δ.2.1) (v Δ.2.2) ∧
       0 < tetDet3 (v δ.1) (v δ.2) (v Δ.2.2) (v Δ.1) ∧
       0 < tetDet3 (v δ.1) (v δ.2) (v Δ.1) (v Δ.2.1)) ∨
      (tetDet3 (v δ.1) (v δ.2) (v Δ.2.1) (v Δ.2.2) < 0 ∧
       tetDet3 (v δ.1) (v δ.2) (v Δ.2.2) (v Δ.1) < 0 ∧
       tetDet3 (v δ.1) (v δ.2) (v Δ.1) (v Δ.2.1) < 0) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsame
    rcases hsame with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨(hsgn _ _ _ _).1 h1, (hsgn _ _ _ _).1 h2, (hsgn _ _ _ _).1 h3⟩
    · exact Or.inr ⟨(hsgn _ _ _ _).2.1 h1, (hsgn _ _ _ _).2.1 h2, (hsgn _ _ _ _).2.1 h3⟩
  have hne_pair : (steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {δ.1, δ.2} ∩
      steffenComplex.polyhedralMap v ''
        steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2}).Nonempty :=
    lemma2_beta_paper steffenComplex hpoly hmδ hmΔ
      (by simpa only [steffenComplex.polyhedralMap_vertex] using hneg)
      (by simpa only [steffenComplex.polyhedralMap_vertex] using hsame_r)
  refine ⟨hne_pair, ?_⟩
  rintro ⟨_, hinj⟩
  obtain ⟨y, ⟨u₁, hu₁, hy₁⟩, ⟨u₂, hu₂, hy₂⟩⟩ := hne_pair
  have hu_eq : u₁ = u₂ := hinj (hy₁.trans hy₂.symm)
  subst hu_eq
  rw [steffenComplex.mem_simplexSet_iff, Finset.coe_subset] at hu₁ hu₂
  have hsupp : u₁.1.support.Nonempty := (steffenComplex.isRelLowerSet_faces
    (steffenComplex.support_mem u₁)).1
  obtain ⟨w, hw⟩ := hsupp
  have hw1 := hu₁ hw
  have hw2 := hu₂ hw
  have ha' : δ.1 ∉ ({Δ.1, Δ.2.1, Δ.2.2} : Finset (Fin 9)) :=
    mt (inTriBool_iff δ.1 Δ).mpr (by rw [ha]; decide)
  have hb' : δ.2 ∉ ({Δ.1, Δ.2.1, Δ.2.2} : Finset (Fin 9)) :=
    mt (inTriBool_iff δ.2 Δ).mpr (by rw [hb]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
  rcases hw1 with rfl | rfl <;> contradiction

/-- Exact-classifier self-intersection witness theorem: when `classifyEdgeTriExact v δ Δ =
.intersectBeta`, `steffenComplex.polyhedralMap v` is not embedded. -/
theorem not_isEmbeddedPolyhedron_of_intersectBeta {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    {δ : Fin 9 × Fin 9} (hδ : δ ∈ steffenEdgePairs)
    {Δ : Fin 9 × Fin 9 × Fin 9} (hΔ : Δ ∈ steffenTriangleTuples)
    (hbeta : classifyEdgeTriExact v δ Δ = EdgeTriStatus.intersectBeta) :
    ¬ steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) :=
  (nonempty_inter_of_intersectBeta_sgn hpoly (realSign_sound v) hδ hΔ hbeta).2

/-! ### Exact Integer-Scaled Interval Certification and Embeddedness of $S_0$ -/

/-- Exact integer interval addition `(a.1 + b.1, a.2 + b.2)`. -/
def ivAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

/-- Definitional equation for `SteffenPolyhedron.ivAdd`. -/
theorem ivAdd_def (a b : ℤ × ℤ) : ivAdd a b = (a.1 + b.1, a.2 + b.2) := rfl

/-- Exact integer interval subtraction `(a.1 - b.2, a.2 - b.1)`. -/
def ivSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)

/-- Definitional equation for `SteffenPolyhedron.ivSub`. -/
theorem ivSub_def (a b : ℤ × ℤ) : ivSub a b = (a.1 - b.2, a.2 - b.1) := rfl

/-- Exact integer interval multiplication enclosing `[a.1, a.2] * [b.1, b.2]`. -/
def ivMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- Definitional equation for `SteffenPolyhedron.ivMul`. -/
theorem ivMul_def (a b : ℤ × ℤ) :
    ivMul a b =
      let p1 := a.1 * b.1
      let p2 := a.1 * b.2
      let p3 := a.2 * b.1
      let p4 := a.2 * b.2
      (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)) := rfl

private lemma ivAdd_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ b.2) :
    ((ivAdd a b).1 : ℝ) ≤ x + y ∧ x + y ≤ (ivAdd a b).2 := by
  dsimp [ivAdd]
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma ivSub_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ b.2) :
    ((ivSub a b).1 : ℝ) ≤ x - y ∧ x - y ≤ (ivSub a b).2 := by
  dsimp [ivSub]
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma mul_mem_min_max {u v₁ v₂ v : ℝ} (hv : v₁ ≤ v ∧ v ≤ v₂) :
    min (u * v₁) (u * v₂) ≤ u * v ∧ u * v ≤ max (u * v₁) (u * v₂) := by
  rcases le_total 0 u with hu | hu
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hv.1 hu),
      le_trans (mul_le_mul_of_nonneg_left hv.2 hu) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hv.2 hu),
      le_trans (mul_le_mul_of_nonpos_left hv.1 hu) (le_max_left _ _)⟩

private lemma ivMul_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ b.2) :
    ((ivMul a b).1 : ℝ) ≤ x * y ∧ x * y ≤ (ivMul a b).2 := by
  dsimp [ivMul]
  push_cast
  have hxy : min ((a.1 : ℝ) * y) (a.2 * y) ≤ x * y ∧
      x * y ≤ max ((a.1 : ℝ) * y) (a.2 * y) := by
    simpa only [mul_comm y] using mul_mem_min_max (u := y) hx
  have ha1 := mul_mem_min_max (u := (a.1 : ℝ)) hy
  have ha2 := mul_mem_min_max (u := (a.2 : ℝ)) hy
  exact ⟨le_trans (min_le_min ha1.1 ha2.1) hxy.1, le_trans hxy.2 (max_le_max ha1.2 ha2.2)⟩

/-- Integer interval enclosure of `S^3 * tetDet3 (v a) (v b) (v c) (v d)` from integer-scaled
coordinate intervals `[lo i k, hi i k]` enclosing `S * v i k`. -/
def tetDet3Iv (lo hi : Fin 9 → Fin 3 → ℤ) (a b c d : Fin 9) : ℤ × ℤ :=
  let u0 := ivSub (lo b 0, hi b 0) (lo a 0, hi a 0)
  let u1 := ivSub (lo b 1, hi b 1) (lo a 1, hi a 1)
  let u2 := ivSub (lo b 2, hi b 2) (lo a 2, hi a 2)
  let v0 := ivSub (lo c 0, hi c 0) (lo a 0, hi a 0)
  let v1 := ivSub (lo c 1, hi c 1) (lo a 1, hi a 1)
  let v2 := ivSub (lo c 2, hi c 2) (lo a 2, hi a 2)
  let w0 := ivSub (lo d 0, hi d 0) (lo a 0, hi a 0)
  let w1 := ivSub (lo d 1, hi d 1) (lo a 1, hi a 1)
  let w2 := ivSub (lo d 2, hi d 2) (lo a 2, hi a 2)
  let t0 := ivMul u0 (ivSub (ivMul v1 w2) (ivMul v2 w1))
  let t1 := ivMul u1 (ivSub (ivMul v0 w2) (ivMul v2 w0))
  let t2 := ivMul u2 (ivSub (ivMul v0 w1) (ivMul v1 w0))
  ivAdd (ivSub t0 t1) t2

/-- Definitional equation for `SteffenPolyhedron.tetDet3Iv`. -/
theorem tetDet3Iv_def (lo hi : Fin 9 → Fin 3 → ℤ) (a b c d : Fin 9) :
    tetDet3Iv lo hi a b c d =
      let u0 := ivSub (lo b 0, hi b 0) (lo a 0, hi a 0)
      let u1 := ivSub (lo b 1, hi b 1) (lo a 1, hi a 1)
      let u2 := ivSub (lo b 2, hi b 2) (lo a 2, hi a 2)
      let v0 := ivSub (lo c 0, hi c 0) (lo a 0, hi a 0)
      let v1 := ivSub (lo c 1, hi c 1) (lo a 1, hi a 1)
      let v2 := ivSub (lo c 2, hi c 2) (lo a 2, hi a 2)
      let w0 := ivSub (lo d 0, hi d 0) (lo a 0, hi a 0)
      let w1 := ivSub (lo d 1, hi d 1) (lo a 1, hi a 1)
      let w2 := ivSub (lo d 2, hi d 2) (lo a 2, hi a 2)
      let t0 := ivMul u0 (ivSub (ivMul v1 w2) (ivMul v2 w1))
      let t1 := ivMul u1 (ivSub (ivMul v0 w2) (ivMul v2 w0))
      let t2 := ivMul u2 (ivSub (ivMul v0 w1) (ivMul v1 w0))
      ivAdd (ivSub t0 t1) t2 := rfl

private lemma tetDet3Iv_mem {S : ℝ} (lo hi : Fin 9 → Fin 3 → ℤ)
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i k, (lo i k : ℝ) ≤ S * v i k ∧ S * v i k ≤ (hi i k : ℝ)) (a b c d : Fin 9) :
    ((tetDet3Iv lo hi a b c d).1 : ℝ) ≤ S ^ 3 * tetDet3 (v a) (v b) (v c) (v d) ∧
      S ^ 3 * tetDet3 (v a) (v b) (v c) (v d) ≤ ((tetDet3Iv lo hi a b c d).2 : ℝ) := by
  have hval : S ^ 3 * tetDet3 (v a) (v b) (v c) (v d) =
      (S * v b 0 - S * v a 0) * ((S * v c 1 - S * v a 1) * (S * v d 2 - S * v a 2) -
        (S * v c 2 - S * v a 2) * (S * v d 1 - S * v a 1)) -
      (S * v b 1 - S * v a 1) * ((S * v c 0 - S * v a 0) * (S * v d 2 - S * v a 2) -
        (S * v c 2 - S * v a 2) * (S * v d 0 - S * v a 0)) +
      (S * v b 2 - S * v a 2) * ((S * v c 0 - S * v a 0) * (S * v d 1 - S * v a 1) -
        (S * v c 1 - S * v a 1) * (S * v d 0 - S * v a 0)) := by
    rw [tetDet3_expand]
    ring
  rw [hval, tetDet3Iv_def]
  exact ivAdd_mem (ivSub_mem
    (ivMul_mem (ivSub_mem (hb b 0) (hb a 0))
      (ivSub_mem (ivMul_mem (ivSub_mem (hb c 1) (hb a 1)) (ivSub_mem (hb d 2) (hb a 2)))
        (ivMul_mem (ivSub_mem (hb c 2) (hb a 2)) (ivSub_mem (hb d 1) (hb a 1)))))
    (ivMul_mem (ivSub_mem (hb b 1) (hb a 1))
      (ivSub_mem (ivMul_mem (ivSub_mem (hb c 0) (hb a 0)) (ivSub_mem (hb d 2) (hb a 2)))
        (ivMul_mem (ivSub_mem (hb c 2) (hb a 2)) (ivSub_mem (hb d 0) (hb a 0))))))
    (ivMul_mem (ivSub_mem (hb b 2) (hb a 2))
      (ivSub_mem (ivMul_mem (ivSub_mem (hb c 0) (hb a 0)) (ivSub_mem (hb d 1) (hb a 1)))
        (ivMul_mem (ivSub_mem (hb c 1) (hb a 1)) (ivSub_mem (hb d 0) (hb a 0)))))

/-- Certified strict sign (`1` if `0 < lo`, `-1` if `hi < 0`, `0` otherwise) of an integer interval
`iv : ℤ × ℤ`. -/
def ivSign (iv : ℤ × ℤ) : ℤ :=
  if 0 < iv.1 then 1 else if iv.2 < 0 then -1 else 0

/-- Definitional equation for `SteffenPolyhedron.ivSign`. -/
theorem ivSign_def (iv : ℤ × ℤ) :
    ivSign iv = if 0 < iv.1 then 1 else if iv.2 < 0 then -1 else 0 := rfl

/-- Evaluates the Section 3 edge-triangle algorithm using integer-scaled interval bounds
`lo, hi : Fin 9 → Fin 3 → ℤ`. -/
def classifyEdgeTriIv (lo hi : Fin 9 → Fin 3 → ℤ)
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) : EdgeTriStatus :=
  evalAlgorithmPair (fun a b c d ↦ ivSign (tetDet3Iv lo hi a b c d)) δ Δ

/-- Definitional equation for `SteffenPolyhedron.classifyEdgeTriIv`. -/
theorem classifyEdgeTriIv_def (lo hi : Fin 9 → Fin 3 → ℤ)
    (δ : Fin 9 × Fin 9) (Δ : Fin 9 × Fin 9 × Fin 9) :
    classifyEdgeTriIv lo hi δ Δ =
      evalAlgorithmPair (fun a b c d ↦ ivSign (tetDet3Iv lo hi a b c d)) δ Δ := rfl

private lemma ivSign_sound {S : ℝ} (hS : 0 < S) (lo hi : Fin 9 → Fin 3 → ℤ)
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i k, (lo i k : ℝ) ≤ S * v i k ∧ S * v i k ≤ (hi i k : ℝ))
    (a b c d : Fin 9) :
    (ivSign (tetDet3Iv lo hi a b c d) = 1 → 0 < tetDet3 (v a) (v b) (v c) (v d)) ∧
    (ivSign (tetDet3Iv lo hi a b c d) = -1 → tetDet3 (v a) (v b) (v c) (v d) < 0) ∧
    (ivSign (tetDet3Iv lo hi a b c d) = 0 ∨
      ivSign (tetDet3Iv lo hi a b c d) = 1 ∨
      ivSign (tetDet3Iv lo hi a b c d) = -1) := by
  obtain ⟨hlo, hhi⟩ := tetDet3Iv_mem lo hi hb a b c d
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  dsimp [ivSign]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · by_cases h1 : 0 < (tetDet3Iv lo hi a b c d).1
    · have h1' : (0 : ℝ) < ((tetDet3Iv lo hi a b c d).1 : ℝ) := by exact_mod_cast h1
      have hmul : 0 < S ^ 3 * tetDet3 (v a) (v b) (v c) (v d) := lt_of_lt_of_le h1' hlo
      exact pos_of_mul_pos_right hmul hS3.le
    · by_cases h2 : (tetDet3Iv lo hi a b c d).2 < 0 <;> simp [h1, h2] at h
  · by_cases h1 : 0 < (tetDet3Iv lo hi a b c d).1
    · simp [h1] at h
    · by_cases h2 : (tetDet3Iv lo hi a b c d).2 < 0
      · have h2' : ((tetDet3Iv lo hi a b c d).2 : ℝ) < 0 := by exact_mod_cast h2
        have hmul : S ^ 3 * tetDet3 (v a) (v b) (v c) (v d) < 0 := lt_of_le_of_lt hhi h2'
        nlinarith
      · simp [h1, h2] at h
  · split_ifs <;> simp

/-- Interval-certification embeddedness theorem: if `S > 0`, `lo ≤ S * v ≤ hi`, and every
`(δ, Δ)` pair satisfies `classifyEdgeTriIv lo hi δ Δ ∉ {.undecided, .intersectBeta}`, then
`steffenComplex.polyhedralMap v` is an embedded polyhedron. -/
theorem isEmbeddedPolyhedron_of_iv_clean {S : ℝ} (hS : 0 < S) (lo hi : Fin 9 → Fin 3 → ℤ)
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    (hb : ∀ i k, (lo i k : ℝ) ≤ S * v i k ∧ S * v i k ≤ (hi i k : ℝ))
    (hall : ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      classifyEdgeTriIv lo hi δ Δ ≠ EdgeTriStatus.undecided ∧
      classifyEdgeTriIv lo hi δ Δ ≠ EdgeTriStatus.intersectBeta) :
    steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) :=
  isEmbeddedPolyhedron_of_algorithm_clean_sgn hpoly (ivSign_sound hS lo hi hb) hall

/-- Interval-certification self-intersection theorem: if `classifyEdgeTriIv lo hi δ Δ =
.intersectBeta`, then `f(Δ_δ)` intersects `f(Δ_Δ)` and `steffenComplex.polyhedralMap v` is not
embedded. -/
theorem nonempty_inter_of_iv_intersectBeta {S : ℝ} (hS : 0 < S) (lo hi : Fin 9 → Fin 3 → ℤ)
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hpoly : steffenComplex.IsPolyhedron (steffenComplex.polyhedralMap v))
    (hb : ∀ i k, (lo i k : ℝ) ≤ S * v i k ∧ S * v i k ≤ (hi i k : ℝ))
    {δ : Fin 9 × Fin 9} (hδ : δ ∈ steffenEdgePairs)
    {Δ : Fin 9 × Fin 9 × Fin 9} (hΔ : Δ ∈ steffenTriangleTuples)
    (hbeta : classifyEdgeTriIv lo hi δ Δ = EdgeTriStatus.intersectBeta) :
    (steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {δ.1, δ.2} ∩
      steffenComplex.polyhedralMap v '' steffenComplex.simplexSet {Δ.1, Δ.2.1, Δ.2.2}).Nonempty ∧
      ¬ steffenComplex.IsEmbeddedPolyhedron (steffenComplex.polyhedralMap v) :=
  nonempty_inter_of_intersectBeta_sgn hpoly (ivSign_sound hS lo hi hb) hδ hΔ hbeta

private lemma steffenBox0_clean_first :
    ((steffenEdgePairs.take 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma steffenBox0_clean_second :
    ((steffenEdgePairs.drop 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma steffenBox0_all_clean :
    ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ ≠
        EdgeTriStatus.undecided ∧
      classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ ≠
        EdgeTriStatus.intersectBeta := by
  have hall : (steffenEdgePairs.all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
    rw [← List.take_append_drop 11 steffenEdgePairs, List.all_append, steffenBox0_clean_first,
      steffenBox0_clean_second]
    rfl
  intro δ hδ Δ hΔ
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall δ hδ) Δ hΔ
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact h1

/-- **Main Theorem (Section 4)**: Steffen's flexible polyhedron $S_0$ (`steffenPolyhedron`) is
embedded in $\mathbb{R}^3$ (`steffenComplex.IsEmbeddedPolyhedron steffenPolyhedron`). -/
theorem steffenPolyhedron_isEmbedded :
    steffenComplex.IsEmbeddedPolyhedron steffenPolyhedron := by
  rw [steffenPolyhedron_def]
  exact isEmbeddedPolyhedron_of_iv_clean (by norm_num : (0 : ℝ) < 10000)
    steffenVertexScaledLo steffenVertexScaledHi steffenPolyhedron_isPolyhedron
    steffenVertex_scaled_bounds steffenBox0_all_clean

end

end SteffenPolyhedron
