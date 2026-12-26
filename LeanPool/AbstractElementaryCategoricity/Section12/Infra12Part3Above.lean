/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3Inactive
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3Active

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:56-62
- step: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes.
- excerpt: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes. At
  a sufficiently closed uniform level, a prescribed boundary isomorphism between two n-axis systems
  preserves the bounded K-diagram of every occurrence-tagged boundary list, computed in the
  respective top models.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled by cases on the top label (aec.tex 4680
  "If the top label is inactive ... We may assume the top label is active.") from
  `infra_12_3_inactive` and `infra_12_3_active`.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared
  diagram is infinite (`hσinf : aleph0 ≤ σ`); aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a
  categoricity cardinal for every infinite σ" (bounded diagrams are defined for infinite bounds
  only) and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (_hσinf : aleph0 ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i =>
                Y.le (Finset.subset_univ _)
                  (h.onFace (occ i).1.val (occ i).1.property (occ i).2))
                := by
  by_cases htop : Finset.univ ∈ L
  · exact infra_12_3_active K D hD hD0 hls0 SD hL htop
  · exact infra_12_3_inactive K D hD hD0 hls0 SD hL htop

end
end AEC
