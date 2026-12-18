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
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620
- step: the root of the branch: the stage X itself, with no level passed.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 14): takes `hls0` (a hypothesis of
  `infra_11_10_tb_build`), used only to see that the vertices are nonempty for the unused marks of
  the levels not yet passed. stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s
  own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The root stage (aec.tex 4494): `X` with the identity arrows and no marked level. -/
theorem infra_11_10_tb_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} (w : TbWitness Gb hμ X labs hlabs) {β : Type u}
    (f : β → Occurrence K S (W.asSystem hμ X)) {J : Type u} (b : J → Bool)
    (hls0 : ls K ≤ D.lam0) :
    ∃ a : TbStage w f b, a.done = ∅ := by
  classical
  have hne : Nonempty D.M0.carrier := by
    refine Cardinal.mk_ne_zero_iff.mp ?_
    have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
    rw [h1]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos ((isLSBound_ls K).1.trans hls0)).ne'
  obtain ⟨x0⟩ := hne
  refine ⟨{ V := X
            sf := SystemArrow.refl (W.asSystem hμ X)
            hsf := W.structural_iso _ _ _ (W.isStructIso_refl _)
            g := GeometricArrow.idArrow (Gb.G X)
            hg := fun t => by ext; rfl
            hface := fun v => ⟨rfl, fun x => rfl⟩
            extra := fun _ _ => ∅
            hextra := fun s hs => ⟨Set.disjoint_empty _, by
              rw [Set.union_empty]
              ext y
              exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩⟩
            done := ∅
            m := fun p => (Gb.P X).copy _ x0
            hm_extra := fun p hp => hp.elim
            hm_inj := fun p q hp => hp.elim
            hdiag := fun η hη => hη.elim }, rfl⟩

end
end AEC
