/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.RemoveArity83
public import LeanPool.AbstractElementaryCategoricity.Section6.BoundedProducts


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: isolation pulls back.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Isolation pulls back along the union map** (proof of Lemma 8.3, aec.tex 3392-3393): "Every
bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded
tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated." An arrow
`h : Y → V` over `X` sending `b` to `b'` carries `tp(b, c/X)` to `tp(b', h c/X)`; isolation
relative to the mark is a property of the type (transitivity at the level, `GaloisTransAt83`),
and the arrow preserves the diagram of the joint with the fragment (Definition 5.2(3)).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the mark is bounded (`hb`), as the mark of
`Y_H` is (finite, `hmarkC`); diagram preservation is stated for bounded lists.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fifth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_pullback_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (htr : GaloisTransAt83 W μ hμ) (X Y V : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V)) (hg : W.permitted (X := X) (Y := V) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ V))
    (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ V)) (hh : W.permitted (X := Y) (Y := V) h)
    (hcomp : SystemArrow.comp f h = g) (hbm : ∀ i, h.mapOcc (b i) = b' i)
    (hb : #bIdx < μ) (hAll : AllDominated g hg bIdx b') : AllDominated f hf bIdx b := by
  classical
  intro cIdx c hc
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hbc : #(bIdx ⊕ cIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hb hc
  let c' : cIdx → Occurrence K S (W.asSystem hμ V) := fun k => h.mapOcc (c k)
  obtain ⟨ι, Z, hι, hiso⟩ := hAll cIdx c' hc
  have hrefl : W.permitted (X := V) (Y := V) (SystemArrow.refl _) :=
    W.structural_iso V V _ (W.isStructIso_refl V)
  have hcommv : ∀ v, (h.onVertex v).comp (f.onVertex v) =
      ((SystemArrow.refl (W.asSystem hμ V)).onVertex v).comp (g.onVertex v) := by
    intro v; rw [← hcomp]; rfl
  -- "Every bounded tuple of its image in V": `tp(b, c/X) = tp(b', h c/X)` through `h`
  have hq2 : SameGaloisType (asTuple f hf (seqJoint b c)) (asTuple g hg (seqJoint b' c'))
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, V, h, SystemArrow.refl _, hh, hrefl, hcommv, ?_⟩
    rintro (i | k)
    · exact hbm i
    · rfl
  have hm2 : SameGaloisType ((asTuple f hf (seqJoint b c)).marginal (Equiv.refl (bIdx ⊕ cIdx)))
      ((asTuple g hg (seqJoint b' c')).marginal (Equiv.refl (bIdx ⊕ cIdx))) (Equiv.refl bIdx)
      (Equiv.refl bIdx) :=
    ⟨μ, hμ, V, h, SystemArrow.refl _, hh, hrefl, hcommv, fun i => hbm i⟩
  refine ⟨ι, Z, hι, fun q' e' hν hmarg hdiag => ?_⟩
  have hαμ : #((bIdx ⊕ cIdx) ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hbc hι
  have hpres := W.diagram_preserved Y V h hh
    (alignJoint (Equiv.refl _) (typeJoint (p := asTuple f hf (seqJoint b c)) Z)) hαμ hαμ
  have himg : (fun t => (⟨(alignJoint (Equiv.refl _)
        (typeJoint (p := asTuple f hf (seqJoint b c)) Z) t).1,
        h.onVertex _ (alignJoint (Equiv.refl _)
          (typeJoint (p := asTuple f hf (seqJoint b c)) Z) t).2⟩ :
        Occurrence K S (W.asSystem hμ V))) =
      alignJoint (Equiv.refl _) (typeJoint (p := asTuple g hg (seqJoint b' c')) Z) := by
    funext t
    rcases t with ((i | k) | j)
    · exact hbm i
    · rfl
    · change (⟨(Z j).1, h.onVertex _ (f.onVertex _ (Z j).2)⟩ : Occurrence K S (W.asSystem hμ V)) =
        ⟨(Z j).1, g.onVertex _ (Z j).2⟩
      have := DFunLike.congr_fun (hcommv (Z j).1) (Z j).2
      simp only [Language.Embedding.comp_apply] at this
      rw [this]; rfl
  have hpres2 : W.DiagramEq (X := Y) (Y := V)
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple f hf (seqJoint b c)) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple g hg (seqJoint b' c')) Z)) := by
    exact himg ▸ hpres
  have hdiag2 := W.diagram_trans V Y q'.host _ _ _ (W.diagram_symm Y V _ _ hpres2) hdiag
  have hmarg2 := htr X ((asTuple g hg (seqJoint b' c')).marginal (Equiv.refl (bIdx ⊕ cIdx)))
    ((asTuple f hf (seqJoint b c)).marginal (Equiv.refl (bIdx ⊕ cIdx))) (q'.marginal e')
      (Equiv.refl bIdx) (Equiv.refl bIdx) (Equiv.refl bIdx)
    rfl le_rfl (show (q'.marginal e').ν ≤ μ from hν.le) hb hm2.symm hmarg
  -- isolation of `tp(b', h c/X)` relative to `b'`, then back through `h`
  have hS := hiso q' e' hν hmarg2 hdiag2
  exact htr X (asTuple f hf (seqJoint b c)) (asTuple g hg (seqJoint b' c')) q'
    (Equiv.refl (bIdx ⊕ cIdx)) (Equiv.refl (bIdx ⊕ cIdx)) e' rfl le_rfl hν.le hbc hq2 hS

end
end AEC
