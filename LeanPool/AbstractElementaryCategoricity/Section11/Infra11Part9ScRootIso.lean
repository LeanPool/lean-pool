/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootCard
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6Scheme

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:544-548
- step: the root isomorphism behind "In particular G_L is categorical": two pointed systems uniform
  at an eligible level have root models isomorphic over the indicated copy of M_0.
- excerpt: aec.tex 4413 "If X, Y ∈ G_L, an isomorphism e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections
  between the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular
  G_L is categorical at these levels."; 4017 "Proposition 10.6 (Pointed working levels). At all
  sufficiently closed levels µ ..., models with a distinguished strong copy of M_0 whose
  enumeration has diagram ∆ form a categorical working scheme."; 4019 "Bounded-diagram homogeneity
  in Proposition 4.3 carries it between any two instances of ∆ by an isomorphism of the entire
  models."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). INTERPRETATION: "In particular" needs some root isomorphism e_∅ carrying the copy of
  M_0; it is the categoricity of pointed models of Proposition 10.6, proved as in its proof (4019):
  both roots have the fixed diagram ∆ (`IsPointed.root_diagram`), have size µ
  (`infra_11_9_sc_root_card`), and Proposition 4.3 (`SingleModelData.sameD_equiv`) matches the two
  enumerations by an isomorphism at the sufficiently closed single-model level µ. Proved Dec 15
  after the fixed-diagram change (56dae0bf).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_sc_root_iso (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
          ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a := by
  obtain ⟨lam, hlam0, hcard⟩ := infra_11_9_sc_root_card K D hD hD0 hls0
  let T := eligibleTail {μ | LamClosedLevel K μ} (Order.succ lam)
  have hT : EligibleSubclass (singleModelDataOfCategorical K).eligible T :=
    (lamClosedLevel_eligible K).tail _
  refine ⟨T, ⟨Set.subset_univ _, hT.2.1, hT.2.2⟩, ?_⟩
  intro μ hμ X Y PX PY hX hY
  have hlμ : lam < μ := Order.succ_le_iff.mp hμ.2
  have hcX := hcard μ hlμ X PX hX
  have hcY := hcard μ hlμ Y PY hY
  have hs := PX.root_diagram.sameD PY.root_diagram
  have hα : #D.M0.carrier < μ := D.card_eq.trans_lt (hlam0.trans hlμ)
  exact (singleModelDataOfCategorical K).sameD_equiv (hT.1 hμ) hcX hcY hs hα

end
end AEC
