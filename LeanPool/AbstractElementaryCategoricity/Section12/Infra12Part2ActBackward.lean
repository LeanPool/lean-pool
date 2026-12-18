/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActForward
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:492-493
- step: (f) backward step: a bounded match satisfying (15) extends to any requested bounded tuple
  of the target top; the forward step for the interchanged systems and h⁻¹.
- excerpt: aec.tex 4784 "Interchanging the two systems and using h⁻¹ gives the backward step with
  the same invariant."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_backward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ w : β → (Y.vertex Finset.univ).carrier, #β < μ →
          ∃ v : β → (X.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  obtain ⟨T, hT, hF⟩ := infra_12_2_act_forward K D hD hD0 hls0 SD hL htop
  refine ⟨T, hT, fun μ hμ hfew X Y PX PY hXu hYu h hP α β a b hα hab w hw => ?_⟩
  obtain ⟨v, hv⟩ := hF μ hμ hfew Y X PY PX hYu hXu h.symm
    (PrescribedBoundaryIso.isPointed_symm hP) b a hα hab.symm w hw
  exact ⟨v, BoundaryMatch.of_symm hv⟩

end
end AEC
