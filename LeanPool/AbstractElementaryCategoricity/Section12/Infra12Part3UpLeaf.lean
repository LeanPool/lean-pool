/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:182-185
- step: (f) leaf isomorphisms: the induction hypothesis on the (n - 1)-axis worlds C_η and R_ε with
  the boundary prescription b_η gives a full isomorphism j_η : C_η ≃ R_ε.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more, this time to the (n -
  1)-axis worlds C_η and R_ε, with the boundary prescription b_η. Obtain a full isomorphism j_η:
  C_η ≃ R_ε."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note).
- note: proved (Dec 15): one application of `ExactBoundaryLiftingAt` (the induction hypothesis) to
  `C_η`, `R_ε` and `b_η`.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_leaf (K : AbstractElementaryClass.{u}) (D : MinimalData K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} {tailEpsilon : Ordinal.{u}} {α β : Type u}
    {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
    (hlift : ExactBoundaryLiftingAt D m L μ) (Tr : BranchTree K D L Q μ tailEpsilon β X f)
    (η : Set.Iio tailEpsilon → Bool) : Tr.LeafIsoAt η := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hlift _ _ (Tr.PC tailEpsilon le_rfl η) (Tr.PR tailEpsilon le_rfl)
    (Tr.C_uniform tailEpsilon le_rfl η) (Tr.R_uniform tailEpsilon le_rfl)
      (Tr.b tailEpsilon le_rfl η) (Tr.b_pointed tailEpsilon le_rfl η)
  exact ⟨e, h1, h2, h3, h4⟩

end
end AEC
