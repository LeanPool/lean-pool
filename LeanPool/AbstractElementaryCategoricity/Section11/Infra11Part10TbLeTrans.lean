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
- step: composition of arrows of stages.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Arrows of stages compose. -/
theorem infra_11_10_tb_le_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} {a a' a'' : TbStage w f b}
    {k1 : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)} {k2 : GeometricArrow K (Gb.G a'.V) (Gb.G a''.V)}
    (h1 : TbLe a a' k1) (h2 : TbLe a' a'' k2) : TbLe a a'' (k1.compArrow k2) := by
  obtain ⟨sk1, p1, pt1, fa1, c1, s1, d1, m1, e1⟩ := h1
  obtain ⟨sk2, p2, pt2, fa2, c2, s2, d2, m2, e2⟩ := h2
  refine ⟨SystemArrow.comp sk1 sk2, W.comp _ _ p1 p2, fun t => ?_, fun v => ?_, fun t => ?_,
    ?_, d1.trans d2, fun p hp => ?_, ?_⟩
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, pt1 t, pt2 t]
  · obtain ⟨h1', e1'⟩ := fa1 v
    obtain ⟨h2', e2'⟩ := fa2 v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    change (Gb.F a''.V).carrier v (sk2.onVertex v (sk1.onVertex v x)) = _
    rw [e2', e1', GeometricArrow.onVertex_castCarrier, castCarrier_trans,
      GeometricArrow.compArrow_onVertex]
    rfl
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, c1 t, c2 t]
  · calc SystemArrow.comp a.sf (SystemArrow.comp sk1 sk2)
        = SystemArrow.comp (SystemArrow.comp a.sf sk1) sk2 := SystemArrow.ext (fun v => rfl)
      _ = a''.sf := by rw [s1, s2]
  · rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply, m1 p hp, m2 p (d1 hp)]
  · rintro s hs _ ⟨x, hx, rfl⟩
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply]
    exact e2 s hs ⟨_, e1 s hs ⟨x, hx, rfl⟩, rfl⟩

end
end AEC
