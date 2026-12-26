/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartEls

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart positions of J_H, W_H in the expansion, term-defined on their supports.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3374 "Coordinate functions and representations preserve finite
  support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per
  position"; 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y
  ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective
  sample orders ... The initial partial maps are order embeddings by the recorded comparisons". A
  chart position of `J_I` (resp. `W_I`) is a chart element of `A.EH`, in the chart order.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed chart elements
`cH` (`Lemma83GeneralChartEls`) instead of arbitrary `cJH`, `cWH`, and with "the positions of an
element supported in `s` are terms over the bundle of `s`" instead of per-position support functions
(3374 "Coordinate functions and representations preserve finite support. Thus the positions
representing u in J_H + W_H use a fixed finite number of indices per position"; the paper never
claims canonical minimal supports). The `Z_H`-clause is dropped (3374 concerns `J_H + W_H`). The
term clauses moved to `infra_83_eval_supp_general`. -/
theorem infra_83_eval_chartlink_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {_DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL)
      (A : EvalCol83G SL Hc) :
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 0 I hI
          a]) ∧
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 2) ![cH Hc A 2 I hI a] ∧
          ¬ @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 2 I hI a]) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 0)
          ![cH Hc A 0 I hI a, cH Hc A 0 I hI b] ↔ a < b) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 2)
          ![cH Hc A 2 I hI a, cH Hc A 2 I hI b] ↔ a < b) := by
  intro I _ _ _ hI
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  have r1 : ∀ (t : Fin 3) (u : OCol83.Idx I) (p : G Hc t u.val.card.pred) (r : SL.L.Relations 1),
      Language.Structure.RelMap r ![cH Hc A t I hI (chι Hc t I u p)] ↔
        Language.Structure.RelMap r ![Hull83.hullVal (wit Hc u.val.card.pred).v p.val] :=
    fun t u p r => by
      rw [cH_spec]
      exact (emb_rel1 (Es Hc A I hI u) r p.val).trans
        (emb_rel1 (Hull83.hullEmb (wit Hc u.val.card.pred).v) r p.val).symm
  have r2 : ∀ (t : Fin 3) (a b : Ch Hc t I),
      Language.Structure.RelMap (SL.chartLt t) ![cH Hc A t I hI a, cH Hc A t I hI b] ↔ a < b := by
    intro t a b
    obtain ⟨u, p, rfl⟩ := chι_surj Hc t I a
    obtain ⟨u', q, rfl⟩ := chι_surj Hc t I b
    rw [← chι_lift Hc t I (w := OCol83.up u u') Finset.subset_union_left p,
      ← chι_lift Hc t I (w := OCol83.up u u') Finset.subset_union_right q,
      cH_spec, cH_spec, (chι Hc t I _).lt_iff_lt, lt_iff]
    exact (emb_rel2 (Es Hc A I hI _) _ _ _).trans (emb_rel2 (Hull83.hullEmb _) _ _ _).symm
  refine ⟨fun a => ?_, fun a => ?_, r2 0, r2 2⟩
  · obtain ⟨u, p, rfl⟩ := chι_surj Hc 0 I a
    exact (r1 0 u p _).2 p.property.1
  · obtain ⟨u, p, rfl⟩ := chι_surj Hc 2 I a
    exact ⟨(r1 2 u p _).2 p.property.1, fun h => p.property.2 rfl ((r1 2 u p _).1 h)⟩

end Charts83G
end AEC
