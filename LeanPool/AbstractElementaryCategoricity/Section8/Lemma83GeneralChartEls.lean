/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83EvalRetGeneral

/-!
# Lemma 8.3, any scheme: the chart positions of the evaluation in `EH` (definitions)

aec.tex 3377-3383: "The specified positions match those representing an actual tuple u_* ∈ Y ...
The initial partial maps are order embeddings by the recorded comparisons." A chart position of
`J_I` (`W_I`, `Z_I`) is a hull chart element over a finite support `u`; it is sent to its value in
`EH` on the bundle of the distinguished sequence on `u` (`Es`), independently of `u` (`cH_spec`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): definitional part of the leaves
`infra_83_eval_supp_general`, `infra_83_eval_chartlink_general`.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)

theorem chι_surj (t : Fin 3) (I : Type u) [LinearOrder I] (z : Ch Hc t I) :
    ∃ (u : OCol83.Idx I) (p : G Hc t u.val.card.pred), chι Hc t I u p = z :=
  OCol83.iota_surj (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
    (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) z

theorem chι_lift (t : Fin 3) (I : Type u) [LinearOrder I] {u w : OCol83.Idx I} (h : u.val ⊆ w.val)
    (p : G Hc t u.val.card.pred) :
    chι Hc t I w (OCol83.phiH (hG Hc t) I h p) = chι Hc t I u p :=
  OCol83.iota_comp (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
    (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) h p

/-- The chart position `z` of kind `t` in `EH`. -/
noncomputable def cH (t : Fin 3) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ A.T) (z : Ch Hc t I) : A.EH I hI :=
  Es Hc A I hI (chι_surj Hc t I z).choose (chι_surj Hc t I z).choose_spec.choose.val

theorem cH_spec (t : Fin 3) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ A.T) (u : OCol83.Idx I) (p : G Hc t u.val.card.pred) :
    cH Hc A t I hI (chι Hc t I u p) = Es Hc A I hI u p.val := by
  have key : ∀ (u' : OCol83.Idx I) (q : G Hc t u'.val.card.pred), chι Hc t I u' q = chι Hc t I u p →
      Es Hc A I hI u' q.val = Es Hc A I hI u p.val := by
    intro u' q hq
    let w := OCol83.up u' u
    have h1 : u'.val ⊆ w.val := Finset.subset_union_left
    have h2 : u.val ⊆ w.val := Finset.subset_union_right
    have e : OCol83.phiH (hG Hc t) I h1 q = OCol83.phiH (hG Hc t) I h2 p := by
      apply (chι Hc t I w).injective
      rw [chι_lift, chι_lift]
      exact hq
    rw [← Es_compat Hc A I hI h1, ← Es_compat Hc A I hI h2]
    exact congrArg (fun r : G Hc t w.val.card.pred => Es Hc A I hI w r.val) e
  exact key _ _ (chι_surj Hc t I _).choose_spec.choose_spec

end Charts83G
end AEC
