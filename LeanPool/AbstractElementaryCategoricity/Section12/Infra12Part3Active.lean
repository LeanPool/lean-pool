/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.StepOfShape
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3ActZero
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3ActLower
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3ActUpper
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:70
- step: top label active: split off the last axis k, read both systems as steps of shape Q in G_L
  on a, and refute a failing comparison by the binary tree of branch worlds and the orbit bound of
  Lemma 6.1.
- excerpt: aec.tex 4680 "We may assume the top label is active."; 4682 "Write the axis set as a ∪
  \{k\}, with k last and \textbar a\textbar{} = n - 1. Splitting off k writes the two systems as
  $X^{-} \longrightarrow Y^{-}, X^{+} \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; "If
  joint comparison fails, choose bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper
  vertices of $ Y^{-}$ witnessing failure"; "We construct a binary tree of branch worlds $ C_{η}$
  in $ G_{L},$ for η ∈ ≤ε2, and a single increasing reference chain $ (R_{i}: i ≤$ ε)"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): active-top case of `infra_12_3_above` (aec.tex
  4682–4760). Open; next split (once Section 12's step-of-shape-Q systems in G_L, branch worlds and
  the reference chain are definitions): splitting off the last axis, the failing lists (13), the
  tree of branch worlds with boundary maps (14), the successor and limit stages, and the
  orbit-count contradiction.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembly by cases on the admissible family:
  zero axes (`infra_12_3_act_zero`); on one more axis, no occurrence on a face containing the last
  axis (`infra_12_3_act_lower`, aec.tex 4694) or some upper test (`infra_12_3_act_upper`, the tree
  argument 4682–4720). Levels: the upper class intersected with the tail of the lower threshold.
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

theorem infra_12_3_active (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∈ L) :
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
  cases hL with
  | nil =>
    obtain ⟨T, hT, hTμ⟩ := infra_12_3_act_zero K D hD hD0 hls0 SD
    exact ⟨T, hT, fun μ hμ _ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc =>
      hTμ μ hμ X Y PX PY hX hY h hh occ hα σ hσ hσinf hXc hYc⟩
  | step hL₀ hQ hup =>
    obtain ⟨T, hT, hTμ⟩ := infra_12_3_act_upper K D hD hD0 hls0 SD hL₀ hQ hup htop
    obtain ⟨θ, hθ⟩ := infra_12_3_act_lower K D hD hD0 hls0 SD hL₀ hQ hup
    refine ⟨{μ | μ ∈ T ∧ θ ≤ μ}, hT.tail θ,
      fun μ hμ hlift X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc => ?_⟩
    · by_cases hu : ∃ i, Fin.last _ ∈ (occ i).1.val
      · exact hTμ μ hμ.1 hlift X Y PX PY hX hY h hh occ hα hu σ hσ hσinf hXc hYc
      · exact hθ μ hμ.2 X Y PX PY hX hY h hh occ (fun i hi => hu ⟨i, hi⟩) σ hσ hσinf hXc hYc

end
end AEC
