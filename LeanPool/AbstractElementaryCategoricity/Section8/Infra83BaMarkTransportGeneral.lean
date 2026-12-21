/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83BaMarkLocateGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.InfraGaloisTransportPermitted

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the mark's type is unchanged along Y_H → L_H → L ← Y.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3379, 3378): "The host-order embedding identifies u with
u_*"; "Extend the partial matches to embeddings of the entire orders J_H, W_H".
`toLH`, `G`, and `toL` are permitted, and `hcomm` matches the base. With (the location of) the
mark, `tp(b / X_H)` equals `tp(u_* / toA(X_H))`.
interpretation: the arrows are `Y_H → L_H → L` and `Y → L`, not `Y_H → Y`. -/
theorem infra_83_ba_mark_transport_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hG : W.permitted (X := D.LH I hI) (Y := E.Sm.L) G)
    (hcomm : ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)))
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx)
    (hloc : ∀ k,
      (⟨(D.b I hI k).1, G.onVertex (D.b I hI k).1
          ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2)⟩ :
          Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
        ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2⟩) :
    SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
      (((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA))
      (Equiv.refl _) (Equiv.refl _) := by
  -- One amalgam: `toLH` then `G` against `toL`. That is the composite of
  -- `infra_galois_transport_permitted` along those three arrows; the two
  -- intermediate tops are the identity, so the witnesses paste without a
  -- separate transitivity lemma. `hcomm` matches the base and `hloc` the mark.
  refine ⟨E.Sm.M.μ, E.Sm.M.hμ, E.Sm.L,
      SystemArrow.comp (D.toLH I hI) G, E.Sm.toL,
      W.comp (D.toLH I hI) G (hLS.1 I hI).2 hG, E.Sm.toL_arrow, fun v => ?_, fun i => ?_⟩
  · ext x
    simp only [SystemArrow.comp, Language.Embedding.comp_apply]
    exact hcomm v x
  · simp only [asTuple, TupleOver.restrict, Equiv.refl_symm, SystemArrow.comp]
    exact hloc i

end
end AEC
