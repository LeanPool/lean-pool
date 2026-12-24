/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:626-627
- step: the identity arrow of a stage.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The identity of a stage is an arrow of stages. -/
theorem infra_11_10_tb_le_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} (a : TbStage w f b) :
    TbLe a a (GeometricArrow.idArrow (Gb.G a.V)) := by
  refine ⟨SystemArrow.refl (W.asSystem hμ a.V),
    W.structural_iso _ _ _ (W.isStructIso_refl _), fun t => by ext; rfl,
    fun v => ⟨rfl, fun x => rfl⟩, fun t => by ext; rfl, SystemArrow.ext (fun v => rfl),
    subset_rfl, fun p _ => rfl, ?_⟩
  rintro s hs _ ⟨y, hy, rfl⟩
  exact hy

end
end AEC
