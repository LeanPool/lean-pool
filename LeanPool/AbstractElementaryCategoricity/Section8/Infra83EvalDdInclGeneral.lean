/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralChartsObj
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83XYNaturalGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the inclusion and Y_H → L_H carry the distinguished data.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- An arrow between presentations with fixed data that sends each fixed term to itself preserves
the distinguished data (Definition 5.2(2), aec.tex 2103; aec.tex 4072). -/
theorem preserves_of_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {DD : DistinguishedData W} {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} {N : General.NaturalPresentation W fs Adm}
    {ft : FixedTerms fs} (h : DDFixedAt DD N ft)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {I I' : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
    [LinearOrder I'] [Nonempty I'] [Fact (Adm I')] (hI : #I = μ) (hI' : #I' = ν)
    (f : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hν (N.pres hν I' hI')))
    (hf : ∀ j, f.onVertex (ft.vtx j) (N.e hμ I hI _ (fs.realize _ (ft.term j))) =
      N.e hν I' hI' _ (fs.realize _ (ft.term j))) :
    DD.Preserves f := by
  obtain ⟨label, -, hd⟩ := h
  obtain ⟨σ, hσ⟩ := hd hμ I hI
  obtain ⟨σ', hσ'⟩ := hd hν I' hI'
  refine ⟨σ.trans σ'.symm, fun i => ⟨?_, ?_⟩⟩
  · rw [Equiv.trans_apply, (hσ' _).1, (hσ i).1, σ'.apply_symm_apply]
  · rw [Equiv.trans_apply, (hσ i).2, (hσ' _).2]
    simp only [SystemArrow.mapOcc]
    generalize hk : σ' (σ'.symm (σ i)) = k
    rw [σ'.apply_symm_apply] at hk
    subst hk
    rw [hf]

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- `ι` fixes the fixed terms: in every admissible (witness) sample the two chart evaluations of a
fixed term agree (`SampleLang83G.dd_eval`). -/
theorem ι_fixed (I : Type u) [LinearOrder I] [Nonempty I] (j : SL.ft.ι) :
    (XY Hc).ι I (SL.ft.vtx j) (SL.fs.realize _ (SL.ft.term j)) =
      SL.fs.realize _ (SL.ft.term j) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  let u : OCol83.Idx I := ⟨{i0}, Finset.singleton_nonempty _⟩
  let g : Fin (SL.fs.arity _ (SL.ft.lab0 j)) → G Hc 0 u.val.card.pred :=
    fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  let g' : Fin (SL.fs.arity _ (SL.ft.lab0 j)) → G Hc 1 u.val.card.pred :=
    fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have hg : StrictMono g := fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have hg' : StrictMono g' := fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  refine (XY_spec Hc).1 I _ _ _ ⟨u, SL.ft.lab0 j, g, hg, SL.ft.lab0 j, g', hg',
    congrArg _ (SL.ft.eq_term j _ rfl), congrArg _ (SL.ft.eq_term j _ rfl), ?_⟩
  have e1 : (fun a => hv Hc (g' a)) = fun a => (Fin.cast (SL.ft.arity0 j) a).elim0 :=
    funext fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have e0 : (fun a => hv Hc (g a)) = fun a => (Fin.cast (SL.ft.arity0 j) a).elim0 :=
    funext fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  rw [e1, e0]
  exact (SL.dd_eval _ (wit Hc u.val.card.pred).mem j).symm

/-- `λ` fixes the fixed terms (`ι_fixed` and `λ ∘ ι = F(J ↪ J + W)`). -/
theorem lam_fixed (I : Type u) [LinearOrder I] [Nonempty I] (j : SL.ft.ι) :
    (XY Hc).lam I (SL.ft.vtx j) (SL.fs.realize _ (SL.ft.term j)) =
      SL.fs.realize _ (SL.ft.term j) := by
  rw [← ι_fixed Hc I j, (XY Hc).lam_ι, SL.fs.realize_map]
  exact congrArg _ (SL.ft.eq_term j _ rfl)

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the
  componentwise strong embeddings preserving its specified maps and distinguished data"; Definition
  5.2(2) "Fixed distinguished data are included in this request". The inclusion `X_H → Y_H` and
  `Y_H → L_H` carry the distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_eval_dd_general` (the
inclusion clauses).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general. -/
theorem infra_83_eval_dd_incl_general (A : EvalCol83G SL Hc) {DD : DistinguishedData W}
    (_harr : Section8Arrows W DD) (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DD.Preserves (inclo Hc A SL.pres I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        DD.Preserves (toLo Hc A SL.pres I hI)) := by
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI => ?_⟩
  · have : Fact (IsPadded (Ch Hc 0 I)) := ⟨((size Hc A I hI).1 0).2⟩
    have : Fact (IsPadded (Ch Hc 1 I)) := ⟨((size Hc A I hI).1 1).2⟩
    refine preserves_of_fixed hSL ((size Hc A I hI).1 0).1 ((size Hc A I hI).1 1).1
      (inclo Hc A SL.pres I hI) fun j => ?_
    change eYo Hc A SL.pres I hI _ ((XY Hc).ι I _ ((eXo Hc A SL.pres I hI _).symm
      (eXo Hc A SL.pres I hI _ _))) = eYo Hc A SL.pres I hI _ _
    rw [Language.Equiv.symm_apply_apply, ι_fixed]
  · have : Fact (IsPadded (Ch Hc 1 I)) := ⟨((size Hc A I hI).1 1).2⟩
    have : Fact (IsPadded (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)) := ⟨(size Hc A I hI).2.2⟩
    refine preserves_of_fixed hSL ((size Hc A I hI).1 1).1 (size Hc A I hI).2.1
      (toLo Hc A SL.pres I hI) fun j => ?_
    change eLo Hc A SL.pres I hI _ ((XY Hc).lam I _ ((eYo Hc A SL.pres I hI _).symm
      (eYo Hc A SL.pres I hI _ _))) = eLo Hc A SL.pres I hI _ _
    rw [Language.Equiv.symm_apply_apply, lam_fixed]

end Charts83G
end AEC
