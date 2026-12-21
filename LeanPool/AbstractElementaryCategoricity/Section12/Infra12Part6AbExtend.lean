/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:416-419
- step: the layout's testing bound extends equality on tests of size at most g(σ, 0) to every
  bounded test.
- excerpt: aec.tex 4766 "This proves equality on tests of size at most χ. Both tuples have placed
  comparisons over the original permitted layout, so its testing bound gives equality on every
  bounded test, as asserted."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis
  beyond the lemma's own data; CategoricalUnbounded K (aec.tex 519) is used for reindexing natural
  diagrams.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_ab_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K) {J : Type u} [LinearOrder J]
    {B : Type u} (q0 : B → SupportTerm E.lab E.arity J) {μ : Cardinal.{u}}
    {g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}} (hg : LayoutTestingBound K E D q0 μ g)
    {Istar : Type u} [LinearOrder Istar] [Nonempty Istar] (incl : J ↪o Istar)
    {α : Type u} (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hα : #α ≤ σ) (hσμ : σ < μ)
    (t s : α → SupportTerm E.lab E.arity Istar)
    (hsmall : ∀ {ι : Type u} (q : ι → B), #ι ≤ g σ 0 → ∀ (h : #(α ⊕ ι) ≤ σ + g σ 0),
      SameNaturalDiagram K E D (σ + g σ 0) h
        (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
        (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k))))) :
    ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (h : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
      SameNaturalDiagram K E D κ h
        (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
        (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k)))) := by
  intro ι q κ h hκ hκμ
  have key : ∀ {γ : Type u} {κ1 κ2 : Cardinal.{u}} (_e : κ1 = κ2) (h1 : #γ ≤ κ1) (h2 : #γ ≤ κ2)
      {X Y : γ → SupportTerm E.lab E.arity Istar},
      SameNaturalDiagram K E D κ1 h1 X Y → SameNaturalDiagram K E D κ2 h2 X Y := by
    rintro γ _ _ rfl h1 h2 X Y hh
    exact hh
  let c : PEmpty.{u+1} → SupportTerm E.lab E.arity J := PEmpty.elim
  have eqv : ∀ (ι : Type u), #((α ⊕ PEmpty.{u+1}) ⊕ ι) = #(α ⊕ ι) := fun ι =>
    Cardinal.mk_congr (Equiv.sumCongr (Equiv.sumEmpty α PEmpty) (Equiv.refl ι))
  have h0 : (0 : Cardinal.{u}) < μ := lt_of_le_of_lt bot_le hσμ
  have hadd : σ + 0 + g σ 0 = σ + g σ 0 := by rw [add_zero]
  have hfin := hg incl σ 0 hσ hα (by simp) hσμ h0 t s c ?_ q κ ((eqv ι).le.trans h) hκ hκμ
  · have h3 := SameNaturalDiagram.comp hκ hfin h (Sum.map Sum.inl id)
    convert h3 using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
  · intro ι' q' hq' h'
    have h2 : #(α ⊕ ι') ≤ σ + g σ 0 := (eqv ι').symm.le.trans (h'.trans_eq hadd)
    have h4 := hsmall q' hq' h2
    have h5 := SameNaturalDiagram.comp (hσ.trans le_self_add) h4 (h'.trans_eq hadd)
      (Sum.elim (Sum.elim Sum.inl PEmpty.elim) Sum.inr)
    refine key hadd.symm (h'.trans_eq hadd) h' ?_
    convert h5 using 2 <;> (rename_i x; rcases x with (x | x) | x <;> first | rfl | exact x.elim)

end
end AEC
