/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsObj
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ChartsSizeGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the values of F^b on finite suborders are bounded.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- **Bounded values on finite suborders** (proof of Lemma 8.3: 3339 "a fixed set-sized finitary
term template F^b"; 3388 "Choose nested bounded lists exhausting Y_H"; 3363 "a sufficiently closed
input size λ"): for `#I` in the evaluation class, the values of `F^b` on nonempty finite suborders
of `I` have their `Y`-vertices of size at most a common `κ < #I` (its chart orders are colimits of
hulls of size at most
`|L| + ℵ₀`, `OCol83.card_col_le`, and the template of `C` has labels of size below `#I`, `hTL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(the field `Template83G.smallF`). -/
theorem infra_83_eval_small_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    ∀ (I : Type u) [LinearOrder I] (_hI : #I ∈ A.T),
      ∃ κ < #I, ∀ (s : Finset I) [Nonempty {x // x ∈ s}] (v : S.Vertex),
      #(((FbT Hc).present {x // x ∈ s}).obj (Sum.inr v)).carrier ≤ κ := by
  classical
  intro I _ hI
  obtain ⟨hω, hL, hLab⟩ := A.hTL _ hI
  have : Fintype S.Vertex := @Fintype.ofFinite _ S.vertexFinite
  let κL : Cardinal.{u} := Finset.univ.sup fun v => #(SL.fs.Lab v)
  have hκL : κL < #I := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hω)).2 fun v _ => hLab v
  refine ⟨max κL (max ℵ₀ SL.L.card), max_lt hκL (max_lt hω hL), fun s _ v => ?_⟩
  let C := Ch Hc 1 {x // x ∈ s}
  let κ : Cardinal.{u} := max ℵ₀ SL.L.card
  have hκ0 : ℵ₀ ≤ κ := le_max_left _ _
  -- the chart order `Z_s` on a finite suborder: finitely many finite supports, hulls of size `≤ κ`
  have hC : #C ≤ κ := by
    refine (OCol83.card_col_le (OCol83.phiH (hG Hc 1) {x // x ∈ s})
      (OCol83.phiH_comp (hG Hc 1) (hG_comp Hc 1) {x // x ∈ s}) κ
      (fun t => charts83_G_card_le Hc 1 _ κ hκ0 (le_max_right _ _))).trans ?_
    exact (mul_le_mul' Cardinal.mk_le_aleph0 le_rfl).trans (Cardinal.aleph0_mul_eq hκ0).le
  -- a value is a label applied to a finite increasing list of positions in `Z_s`
  have hinj : Function.Injective
      (fun t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) C => (t.label, List.ofFn t.pos)) := by
    rintro ⟨l, p, hp⟩ ⟨l', p', hp'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := List.ofFn_injective h2
    subst this
    rfl
  have hY : #((W.template.present C).obj v).carrier ≤
      #(SupportTerm (SL.fs.Lab v) (SL.fs.arity v) C) :=
    Cardinal.mk_le_of_surjective (SL.fs.realize_surjective (I := C) v)
  change #((W.template.present C).obj v).carrier ≤ max κL κ
  refine hY.trans ((Cardinal.mk_le_of_injective hinj).trans ?_)
  have hv : #(SL.fs.Lab v) ≤ κL := Finset.le_sup (f := fun v => #(SL.fs.Lab v)) (Finset.mem_univ v)
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine (Cardinal.mul_le_max _ _).trans (max_le (max_le (hv.trans (le_max_left _ _)) ?_) ?_)
    · exact (Cardinal.mk_list_le_max C).trans (max_le hκ0 hC) |>.trans (le_max_right _ _)
    · exact hκ0.trans (le_max_right _ _)

end Charts83G
end AEC
