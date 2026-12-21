/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:310-313
- step: Lemma 4.7 on the class of valid unequal vectors of a fixed frozen record: a set of
  witnesses, every valid unequal vector dominating one, with a common bound on their base orders.
- excerpt: aec.tex 4746 "Apply Lemma 4.7 to obtain a set of valid unequal vectors such that every
  valid unequal vector dominates one of them."; 4748 "The old parameter orders in this set of
  witnesses have a common cardinal bound."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; Lemma 4.7 in its
  type-theoretic form (`type_u_witness_set`) applies to every class of vectors, so the definability
  remark is not needed in Lean (INTERPRETATION recorded in HOLES-NOTES).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_witness {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
    (D : StableDiagram K) {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
    (F : CFrozen E.lab E.arity σ m) :
    ∃ b : Cardinal.{u}, ∀ w, rBadVector E D 𝒜 F w →
      ∃ v, (∀ c, v c ≤ w c) ∧ ∃ W : RLayout F v,
        ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t} ∧ #W.I ≤ b := by
  obtain ⟨ι, v, hv, hdom⟩ := type_u_witness_set (rBadVector E D 𝒜 F)
  choose W hW using hv
  refine ⟨⨆ i, #(W i).I, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := hdom w hw
  exact ⟨v i, hi, W i, hW i, le_ciSup (f := fun i => #(W i).I) Cardinal.bddAbove_of_small i⟩

end
end AEC
