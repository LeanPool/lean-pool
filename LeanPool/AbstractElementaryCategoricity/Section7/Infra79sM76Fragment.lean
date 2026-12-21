/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sUniformFragment
public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevelT

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded isolating fragment of q_B, of size below ν (Proposition 7.3)
- excerpt: aec.tex 2914 "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B with |W|
  ≤ h(|u, c| + ℵ₀) < ν."
- note: piece of `infra_79s_mixed_76`; single-model source `infra_73_uniform_of_block`. Proved from
  `infra_73s_uniform_fragment` (Prop 7.3 at the large level l) with ν strictly closed under h
  (2804 "A source level is required to be strictly closed under those bound functions").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Prop 7.3 at the larger level: a relatively isolated `q_B` with fewer than `ν` coordinates has
  an isolating fragment of size below `ν`. -/
theorem infra_79s_m76_fragment {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (_hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {B : W.Object l hl} (qB : TupleOver K S W hl B) {uIdx cIdx : Type u}
        (eb : qB.idx ≃ uIdx ⊕ cIdx),
        qB.ν = l → #qB.idx < ν →
        IsRelativelyIsolated qB eb →
        ∃ (ιW : Type u) (Wf : ιW → Occurrence K S (W.asSystem hl B)),
          #ιW < ν ∧ IsIsolatingFragment qB eb Wf := by
  obtain ⟨h, T3, h3, H3⟩ := infra_73s_uniform_fragment W hW T5 hT5
  obtain ⟨Cl⟩ := general_levelClosure W hW T5 hT5
  have hS : EligibleSubclass T5 (testingClosed Cl h) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 h⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 h κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨T3 ∩ testingClosed Cl h, h3.inter hS, ?_⟩
  rintro ν l ⟨-, -, hν0, hνcl⟩ ⟨l3, -⟩ hν hl hνl B qB uIdx cIdx eb hq hidx hiso
  have hσ : #qB.idx + ℵ₀ < ν := add_lt_of_lt hν0.le hidx hν0
  obtain ⟨ι, Z, hι, hZ⟩ := H3 l l3 hl qB eb hq (hidx.trans_le hνl) hiso
  exact ⟨ι, Z, hι.trans_lt (hνcl _ le_add_self hσ), hZ⟩

end
end AEC
