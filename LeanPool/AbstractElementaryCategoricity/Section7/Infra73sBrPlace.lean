/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: Lemma 6.4 placements of a type over the displayed presentation of A
- excerpt: aec.tex 2870 "By Lemma 6.4, give both types placements over the displayed presentation
  of A";
  aec.tex 2630 (Lemma 6.4) "Let P be any chosen parameter set in a well-ordered presentation ...
  one order
  enlargement realizes all these prescriptions simultaneously."
- note: piece of `infra_73s_br_core`; `General.general_64_wellOrdered` with host `q.host`, arrow
  `ψ; q.incl` and prescription `q.val` for every query (coherent by reflexivity), the realizing
  tuple read
  through term representatives (`exists_termRep`, Definition 5.2(2) "Its elements are represented
  by labels
  applied to finite increasing lists"). Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, block restriction: a Lemma 6.4 placement of q over F(I) ≅ A (any scheme).** -/
theorem infra_73s_br_place {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (IsPadded I)] [WellFoundedLT I]
    (hI : #I = μ) {A : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hμ (tail.N.pres hμ I hI)) (W.asSystem hμ A))
    (hψ : W.permitted (X := tail.N.pres hμ I hI) (Y := A) ψ)
    (q : TupleOver K S W hμ A) (hqν : q.ν = μ)
    (σ χ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hσχ : σ < χ) (hχμ : χ < μ) (hpow : χ ^ σ = χ)
    (hb : ∀ v, #(tail.fs.Lab v) < χ) (hα : #q.idx ≤ σ) :
    ∃ (J' : Type u) (_ : LinearOrder J') (_ : Nonempty J') (_ : Fact (IsPadded J'))
      (hJ' : #J' = μ) (slot : I ↪o J')
      (z : q.idx → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J'),
      ∀ {β : Type u} (_ : #β ≤ χ)
        (p : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ I hI))),
        W.DiagramEq (X := q.host) (Y := tail.N.pres hμ J' hJ')
          (Sum.elim q.val (fun b => General.occMap (SystemArrow.comp ψ q.incl) (p b)))
          (Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
            (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p b))) := by
  classical
  obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := q
  dsimp only at hqν hα ⊢
  subst hqν
  have hsame : hν = hμ := proof_irrel _ _
  subst hsame
  have hμC : ν ∈ tail.C.tail := (tail.mem hμT).1
  have hμ0 : ℵ₀ < ν := (tail.mem hμT).2.1
  have hlabμ : ∀ v, #(tail.fs.Lab v) < ν := fun v => (hb v).trans hχμ
  have hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ)
      (p : β → Occurrence K S (W.asSystem hν ((tail.N.atLevel hν).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := host) (Y := host)
        (fun i => Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p b))
          (Sum.map id ι i))
        (Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p (ι b)))) := by
    intro β β' hβ hβ' p ι
    have he : (fun i => Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p b))
        (Sum.map id ι i)) =
        Sum.elim val (fun b => General.occMap (SystemArrow.comp ψ incl) (p (ι b))) := by
      funext i; cases i <;> rfl
    rw [he]
    exact W.diagram_refl _ _
  obtain ⟨J', _, _, _, hJ', slot, z, hz⟩ := General.general_64_wellOrdered hW.core tail.C hμC hμ0
    hlabμ tail.N hI σ χ hσ hσχ hχμ hpow hb (α := idx) hα
    (fun {β} _ _ => host) (fun {β} _ _ => SystemArrow.comp ψ incl)
    (fun {β} _ _ => W.comp ψ incl hψ hincl) (fun {β} _ _ => val) hcoh
  choose rep hrep using tail.N.exists_termRep hν J' hJ'
  refine ⟨J', inferInstance, inferInstance, inferInstance, hJ', slot, fun a => rep (z a), ?_⟩
  intro β hβ p
  have h := hz hβ p
  have he : (fun a => tail.N.occ hν J' hJ' (rep (z a))) = z := funext fun a => hrep (z a)
  rw [he]
  exact h

end
end AEC
