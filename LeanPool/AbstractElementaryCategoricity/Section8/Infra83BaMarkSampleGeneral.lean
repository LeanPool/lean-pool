/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneralSupport

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the sample mark realizes p_X, read back along toA.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Definition 8.1, aec.tex 3303): "for every arrow X → X', including an arrow between
eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
The sample is a marked pair, so its mark realizes `P.assign` (`MarkedPair.realizes`). Read through
`σ : bIdx ≃ M.bIdx` and restricted along `toA`, that is the type of `u_*` over `X_H`. -/
theorem infra_83_ba_mark_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx) :
    SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _) := by
  rcases E.Sm.M.realizes with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  have hRe : SameGaloisType
      (asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k)))
      (P.assign E.Sm.M.hμ E.Sm.M.X) (σ.trans E.Sm.M.realEq) (Equiv.refl _) := by
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := E.Sm.M.realEq.surjective i
    have hk : σ ((σ.trans E.Sm.M.realEq).symm (E.Sm.M.realEq k)) = k := by
      simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hk0 : E.Sm.M.realEq.symm (E.Sm.M.realEq k) = k := by
      simp only [Equiv.symm_apply_apply]
    let occOf (j : E.Sm.M.bIdx) : Occurrence K S (W.asSystem hρ top) :=
      ⟨(E.Sm.M.b j).1, f1.onVertex (E.Sm.M.b j).1 (E.Sm.M.b j).2⟩
    have hb := congrArg occOf hk
    have hb0 := congrArg occOf hk0
    have hvk := hv (E.Sm.M.realEq k)
    simp only [asTuple, Equiv.refl_symm] at hvk ⊢
    exact hb.trans (hb0.symm.trans hvk)
  exact infra_82_sameGalois_restrict_general toA htoA hRe

end
end AEC
