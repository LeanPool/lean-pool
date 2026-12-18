/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the mark computed in the level-ν section, renamed along the isomorphism
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_marginal_section.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The mark computed in the level-`ν` section `U'` and renamed along `φ` has the type of the
large mark restricted along `φ ≫ toA`. -/
theorem infra_79s_id_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {X A' U' : W.Object ν hν} {B U : W.Object l hl}
    (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A'))
    (hφ : W.IsStructIso (X := X) (Y := A') φ)
    (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
    (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
    (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
    (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
    (hf : W.permitted (X := B) (Y := U) f)
    (htoA : W.permitted (X := A') (Y := B) toA) (htoU : W.permitted (X := U') (Y := U) toU)
    (hincl' : W.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v))
    {I : Type u} (bU : I → Occurrence K S (W.asSystem hl U))
    (b' : I → Occurrence K S (W.asSystem hν U'))
    (hb : ∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) :
    SameGaloisType
      (asTuple (SystemArrow.comp φ incl') (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      ((asTuple f hf bU).restrict (SystemArrow.comp φ toA)
        (W.comp φ toA (W.structural_iso X A' φ hφ) htoA))
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨l, hl, U, toU, SystemArrow.refl _, htoU,
    W.structural_iso U U _ (W.isStructIso_refl U), fun v => ?_, fun k => ?_⟩
  · ext x
    have := DFunLike.congr_fun (hsq v) (φ.onVertex v x)
    simp only [SystemArrow.comp, TupleOver.restrict, asTuple, SystemArrow.refl,
      Language.Embedding.comp_apply] at this ⊢
    exact this.symm
  · exact (hb k).symm

end
end AEC
