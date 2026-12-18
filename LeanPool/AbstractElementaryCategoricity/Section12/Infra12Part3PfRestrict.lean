/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5RestrictSystems

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.i) restriction of a pointed uniform step of shape Q to the axes ι (the axes of the face
  s): the restricted arrow, vertexwise the old one, is pointed and a step of shape restrictFamily ι
  Q.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the
  restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i →
  R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is
  either a restriction of that map or one of the upper maps already constructed at a proper subset
  of s. These maps commute on all indicated subfaces by construction. The restriction has at most n
  - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex.";
  4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting
  off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the
  complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction,
  gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond
  `infra_12_3_plus_face`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_pf_restrict (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} (hμ : D.lam0 ≤ μ)
    {C Y : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
    (hC : C.UniformAt μ) (hY : Y.UniformAt μ)
    (i : GeometricArrow K C Y) (hi : i.IsPointed PC PY) (hiQ : i.IsStepOfShape Q μ)
    {k : ℕ} (ι : Fin k ↪o Fin m) (hA : Admissible k (restrictFamily ι L)) :
    ∃ i' : GeometricArrow K (C.restrictAxes ι hA) (Y.restrictAxes ι hA),
      (∀ t, i'.onVertex t = i.onVertex (t.map ι.toEmbedding)) ∧
      i'.IsPointed (PC.restrictAxes hD hls0 (fun t =>
        infra_11_5_card_vertex C.admissible hC hμ t) ι hA)
        (PY.restrictAxes hD hls0 (fun t => infra_11_5_card_vertex Y.admissible hY hμ t) ι hA) ∧
      i'.IsStepOfShape (restrictFamily ι Q) μ := by
  refine ⟨{ onVertex := fun t => i.onVertex (t.map ι.toEmbedding)
            onVertex_strong := fun t => i.onVertex_strong _
            comm := fun h => i.comm _
            extends_piece := fun t ht => i.extends_piece _ ht
            indep_image := fun t S => i.indep_image _ S }, fun t => rfl, fun t => hi _, ?_⟩
  exact ⟨fun t ht => hiQ.1 ht,
    fun t t' ht htt ht' => hiQ.2.1 _ _ ht (Finset.map_subset_map.2 htt) ht',
    fun t ht htQ => hiQ.2.2.1 _ ht htQ, fun t ht htQ => hiQ.2.2.2 _ ht htQ⟩

end
end AEC
