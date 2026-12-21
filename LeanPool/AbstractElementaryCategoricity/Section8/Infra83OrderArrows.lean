/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralBundle

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.3, second sentence (aec.tex 3339): "Order embeddings give the componentwise arrows of
Definition 8.1, also between such levels." Transport `F^b(f)` along the presentations: componentwise
strong embeddings preserving the specified maps (`Section8Arrows`, 3301), commuting with the
inclusions and carrying the mark (`Lemma83Values`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stub, clause (2) of
`Lemma83Conclusion` from the values bundle. -/
theorem infra_83_order_arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u})
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P)
    (eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier)
    (eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier)
    (hV : Lemma83Values W P F T val eX eY) :
    ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
        [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
        (hI : #I ∈ T) (hJ : #J ∈ T),
      ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
        (∀ v x, arr.onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, arr.onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) := by
  classical
  intro I J _ _ _ _ _ _ f hI hJ
  obtain ⟨σ, hσ⟩ := hV.2.1 I J f hI hJ
  obtain ⟨⟨gX, hgX, hX⟩, ⟨gY, hgY, hY⟩⟩ := hV.2.2 I J f hI hJ
  refine ⟨⟨gX, gY, hgX, hgY, ?_, σ, ?_⟩, hX, hY⟩
  · -- the pair commutes: `F^b(f)` is a system arrow of the doubled shape, so it commutes
    -- with the inclusion edge `inl v → inr v`, which the presentations carry to `incl`
    refine SystemArrow.ext fun v => ?_
    ext y
    obtain ⟨x, rfl⟩ := (eX I hI v).surjective y
    have hc := DFunLike.congr_fun ((F.onOrder f).comm
      (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl)) x
    simp only [Language.Embedding.comp_apply] at hc
    change gY.onVertex v ((val I hI).incl.onVertex v (eX I hI v x)) =
      (val J hJ).incl.onVertex v (gX.onVertex v (eX I hI v x))
    rw [(hV.1 I hI).2.1, hY, hX, (hV.1 J hJ).2.1, hc]
  · -- the mark goes to the mark (`Lemma83Values`, mark clause)
    intro k
    rw [hσ k]
    refine Sigma.ext rfl (heq_of_eq ?_)
    conv_lhs => rw [← (eY I hI _).apply_symm_apply ((val I hI).b k).2]
    exact hY _ _

end
end AEC
