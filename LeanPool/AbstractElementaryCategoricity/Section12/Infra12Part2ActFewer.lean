/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:424-427
- step: (a) the fewer-axis lifting classes, finitely many shapes, refined to one common eligible
  class.
- excerpt: aec.tex 4768 "Suppose the top is active and exact lifting is available on fewer axes.
  Refine the uniform levels for Lemma 12.3, the working packages, and the indicated one-dimensional
  layout bounds."; 4815 "For a fixed finite shape the dimension induction used only its finitely
  many proper restrictions."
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

theorem infra_12_2_act_fewer {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ {L : Set (Finset (Fin m))}, Admissible m L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D m L μ) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) := by
  classical
  let P := Σ m : Fin (n + 1), {L' : Set (Finset (Fin m)) // Admissible m L'}
  choose T hT hlift using fun p : P => ih p.1.val p.1.isLt (L := p.2.val) p.2.property
  have key : ∀ s : Finset P, EligibleSubclass Set.univ (⋂ p ∈ s, T p) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have hU : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
        ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
      convert hU using 1
      simp
    · intro p s hp ihs
      rw [Finset.set_biInter_insert]
      exact (hT p).inter ihs
  have : Fintype P := Fintype.ofFinite P
  refine ⟨_, key Finset.univ, fun μ hμ m hm L' hL' => ?_⟩
  have hp := Set.mem_iInter₂.mp hμ ⟨⟨m, hm⟩, ⟨L', hL'⟩⟩ (Finset.mem_univ _)
  exact hlift _ μ hp

end
end AEC
