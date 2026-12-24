/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3Remaining

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:452-454
- step: (d) the invariant (15) holds for the empty match, by Lemma 12.3.
- excerpt: aec.tex 4776 "It includes the equality comparisons needed for a partial injection, and
  initially holds with the empty tuple by Lemma 12.3."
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

theorem infra_12_2_act_match_empty (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        BoundaryMatch SD h μ (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim := by
  obtain ⟨T, hT, hT3⟩ := infra_12_3_remaining K D hD hD0 hls0 SD hL
  refine ⟨T, hT, fun μ hμ hfew X Y PX PY hXu hYu h hP => ?_⟩
  intro γ occ hlt σ hσ hσinf hX hY
  have H := hT3 μ hμ hfew X Y PX PY hXu hYu h hP (α := PEmpty.{u + 1} ⊕ γ)
    (Sum.elim PEmpty.elim occ) hlt σ hσ hσinf hX hY
  convert H using 2 <;> rename_i i <;> rcases i with i | i <;> first | exact i.elim | rfl

end
end AEC
