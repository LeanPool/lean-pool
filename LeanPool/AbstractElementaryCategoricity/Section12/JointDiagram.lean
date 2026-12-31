/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport

/-!
# Preserving the bounded K-diagram of an occurrence-tagged boundary list

- result: Lemma 12.3 (Joint boundary comparisons), the compared statement
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:59-62
- step: definition: a prescribed boundary isomorphism preserves the bounded K-diagram of an
  occurrence-tagged boundary list, computed in the respective top models.
- excerpt: aec.tex 4678 "a prescribed boundary isomorphism between two n-axis systems preserves the
  bounded K-diagram of every occurrence-tagged boundary list, computed in the respective top
  models."; 4666 "A list on the boundary can consequently be specified by assigning a proper face
  to each of its occurrences. Before consistency on actual intersections has been proved, its
  prescribed image means the list obtained by applying the corresponding h_s to each occurrence.";
  4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
- note: INTERPRETATION (Dec 15): the per-list form of the conclusion of `infra_12_3_above`
  (unchanged), with the bound σ infinite (see the 12.3 note of Dec 15); used by the stubs of
  `infra_12_3_active`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- `h` **preserves the bounded K-diagram** of the occurrence-tagged boundary list `occ`: for every
infinite bound `σ`, the list and its prescribed image have the same `σ`-diagram in the tops. -/
def PrescribedBoundaryIso.JointDiagramAt {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (SD : StableDiagram K) {X Y : GeometricSystem K n L}
    (h : PrescribedBoundaryIso K X Y) {α : Type u}
    (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) : Prop :=
  ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (_hσinf : aleph0 ≤ σ)
    (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
    (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
    SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
      (fun i => X.le (Finset.subset_univ _) (occ i).2)
      (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.val (occ i).1.property (occ i).2))

end
end AEC
