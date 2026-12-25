/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.JointDiagram
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2StepZero

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:49-50
- step: zero axes: the boundary is empty, so the only boundary list is empty; its diagrams in the
  two tops agree by pointed categoricity.
- excerpt: aec.tex 4676 "We prove the theorem by induction on the number of axes. At zero axes it
  is pointed categoricity."; 4680 "We may assume the top label is active."
- note: proved (Dec 15) from the zero-axis case of Theorem 12.2 (`infra_12_2_step_zero`, pointed
  categoricity): the strong top isomorphism compares the (empty) boundary lists.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the zero-axis instance of `infra_12_3_active` (the
  paper's splitting needs a last axis k, aec.tex 4682; at zero axes Lemma 12.3 is the comparison of
  the empty list, i.e. of the two tops).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_act_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ (X Y : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0))))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin 0) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          #α < μ → h.JointDiagramAt SD occ := by
  obtain ⟨T, hT, hlift⟩ := infra_12_2_step_zero K D hD hD0 hls0
    (L := ({∅} : Set (Finset (Fin 0)))) Admissible.nil
  refine ⟨T, hT, fun μ hμ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc => ?_⟩
  obtain ⟨e, he, -, -, -⟩ := hlift μ hμ X Y PX PY hX hY h hh
  have huniv : ∀ s : Finset (Fin 0), s = Finset.univ := fun s => Subsingleton.elim _ _
  exact SD.of_strong hσ (X.inK _) (Y.inK _) hXc hYc _ _ (e Finset.univ).toEmbedding hσinf (he _)
    (fun i => absurd (huniv _) (occ i).1.property)

end
end AEC
