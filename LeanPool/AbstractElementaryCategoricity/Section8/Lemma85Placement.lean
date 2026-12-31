/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation

/-! # Simultaneous placement of a successor list for Lemma 8.5 -/

@[expose] public section

namespace AEC

universe u

open Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Realize a new list in `B` with its prescribed diagrams on every `χ`-sized
test. The parameters need not be the image of an object or even form a set of
size `χ`: their two readings only have to agree locally. The strict bound on
their *total* size lets us return from the placement enlargement to `B`. -/
theorem infra_85_place_list {fs : W.template.FiniteSupport}
    (N : NaturalPresentation W fs (fun J _ => IsPadded J))
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (T B : W.Object μ hμ)
    {α A : Type u} (v : α → Occurrence K S (W.asSystem hμ T))
    (src : A → Occurrence K S (W.asSystem hμ T)) (dst : A → Occurrence K S (W.asSystem hμ B))
    {σ χ : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hα : #α ≤ σ) (hσχ : σ < χ) (hχμ : χ < μ)
    (hlab : #(SigLab fs) ≤ χ) (hpow : χ ^ σ = χ) (hA : #A < μ)
    (hmatch : ∀ {β : Type u} (p : β → A), #β ≤ χ →
      W.DiagramEq T B (src ∘ p) (dst ∘ p)) :
    ∃ w : α → Occurrence K S (W.asSystem hμ B), ∀ {β : Type u} (p : β → A), #β ≤ χ →
      W.DiagramEq T B (Sum.elim v (src ∘ p)) (Sum.elim w (dst ∘ p)) := by
  classical
  let I := lvlOrder μ
  have hI : #I = μ := mk_lvlOrder (W.eligible_infinite _ hμ)
  let _ : Fact (IsPadded I) := ⟨⟨⟨Set.univ, Cardinal.mk_univ,
    subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩⟩
  let G := N.pres hμ I hI
  have h0 : #PEmpty.{u+1} < μ := by
    rw [mk_pempty]; exact aleph0_pos.trans_le (W.eligible_infinite _ hμ)
  obtain ⟨toG, hisoG, -⟩ := (W.diagram_iso T G _ _ h0).1 (W.diagram_empty T G)
  obtain ⟨chart, hchart, -⟩ := (W.diagram_iso B G _ _ h0).1 (W.diagram_empty B G)
  have htoG := W.structural_iso _ _ _ hisoG
  have hBG := W.structural_iso _ _ _ hchart
  have hlen {β : Type u} (hβ : #β ≤ χ) : #(α ⊕ β) < μ :=
    WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ hμ)
      ((hα.trans hσχ.le).trans_lt hχμ) (hβ.trans_lt hχμ)
  choose rep hrep using N.exists_termRep hμ I hI
  let dstTerm (a : A) := rep (chart.mapOcc (dst a))
  let srcTerm (o : Occurrence K S (W.asSystem hμ T)) := rep (toG.mapOcc o)
  let q {β : Type u} (p : β → A) := srcTerm ∘ Sum.elim v (src ∘ p)
  let e := (OrderIso.refl I).toOrderEmbedding
  have localMatch {β : Type u} (hβ : #β ≤ χ) (p : β → A) :
      ∃ pl : Placement (SigLab fs) (sigArity fs) I α,
        N.placementRel.R (pl.joint (dstTerm ∘ p)) (q p) := by
    obtain ⟨g, hg, hp⟩ := (W.diagram_iso T B _ _ (hβ.trans_lt hχμ)).1 (hmatch p hβ)
    let f := g.comp chart
    let pl : Placement (SigLab fs) (sigArity fs) I α :=
      { J := I, f := e, z := fun a => rep (f.mapOcc (v a)) }
    refine ⟨pl, N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen hβ) (hlen hβ) e e ?_⟩
    have hs : (fun c => N.occ hμ I hI (SupportTerm.along e (pl.joint (dstTerm ∘ p) c))) =
        f.mapOcc ∘ Sum.elim v (src ∘ p) := by
      funext c; cases c with
      | inl a =>
        change N.occ hμ I hI (SupportTerm.along e (rep (f.mapOcc (v a)))) = _
        rw [show ∀ t, SupportTerm.along e t = t from fun t => SupportTerm.along_refl t]
        exact hrep _
      | inr b =>
        change N.occ hμ I hI (SupportTerm.along e (SupportTerm.along e (dstTerm (p b)))) =
          chart.mapOcc (g.mapOcc (src (p b)))
        rw [show ∀ t, SupportTerm.along e t = t from fun t => SupportTerm.along_refl t,
          show ∀ t, SupportTerm.along e t = t from fun t => SupportTerm.along_refl t]
        exact (hrep _).trans (congrArg chart.mapOcc (hp b))
    rw [hs]
    simp only [e, SupportTerm.along_refl]
    have hq : (fun c => N.occ hμ I hI (q p c)) = toG.mapOcc ∘ Sum.elim v (src ∘ p) :=
      funext fun _ => hrep _
    rw [hq]
    exact W.diagram_trans _ T _ _ _ _ (W.diagram_symm _ _ _ _
      (W.diagram_preserved T G f (W.comp _ _ (W.structural_iso _ _ _ hg) hBG)
        _ (hlen hβ) (hlen hβ))) (W.diagram_preserved T G toG htoG _ (hlen hβ) (hlen hβ))
  obtain ⟨pl, hpl⟩ := N.placementRel.compact_placement dstTerm σ χ hinf hα hσχ hlab hpow
    (fun _ p => q p) (fun _ _ p ι => by
      have h : (fun i => q p (Sum.map id ι i)) = q (p ∘ ι) := by
        funext i; cases i <;> rfl
      rw [h]; exact @N.placementRel.refl _ _ _ (q (p ∘ ι))) (fun hβ p => localMatch hβ p)
  obtain ⟨J, _, _, _, hJ, slot, inc, z, hslot, hz⟩ :=
    N.exists_adm_hull hI ((hinf.trans_lt hσχ).trans hχμ) pl.f
      ((hα.trans hσχ.le).trans_lt hχμ) pl.z
  obtain ⟨arr, harr, hact⟩ := N.arrow hμ hμ I J slot hI hJ
  let f := chart.comp arr
  have hf := W.comp chart arr hBG harr
  obtain ⟨back, hback, hfix⟩ := (W.diagram_iso (N.pres hμ J hJ) B _ _ hA).1
    (W.diagram_symm _ _ _ _ (W.diagram_preserved B _ f hf dst hA hA))
  refine ⟨fun a => back.mapOcc (N.occ hμ J hJ (z a)), fun {β} p hβ => ?_⟩
  let jt := Sum.elim z (fun b => SupportTerm.along slot (dstTerm (p b)))
  have heq : pl.joint (dstTerm ∘ p) = fun c => SupportTerm.along inc (jt c) := by
    funext c; cases c with
    | inl a => exact (hz a).symm
    | inr b => exact SupportTerm.ext_of_label_eq rfl fun _ => (hslot _).symm
  have hd : N.NatDiag (pl.joint (dstTerm ∘ p)) (q p) := hpl hβ p
  have hqe : q p = fun c => SupportTerm.along e (q p c) :=
    funext fun _ => (SupportTerm.along_refl _).symm
  rw [heq, hqe] at hd
  have hread := N.natDiag_of_along jt (q p) inc e hd hμ hμ J I hJ hI
    (hlen hβ) (hlen hβ) (OrderIso.refl J).toOrderEmbedding e
  simp only [e, SupportTerm.along_refl] at hread
  have hsource : (fun c => N.occ hμ I hI (q p c)) = toG.mapOcc ∘ Sum.elim v (src ∘ p) :=
    funext fun _ => hrep _
  rw [hsource] at hread
  apply W.diagram_trans _ _ _ _ _ _ (W.diagram_preserved T G toG htoG _ (hlen hβ) (hlen hβ))
  apply W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hread)
  apply (W.diagram_iso _ _ _ _ (hlen hβ)).2
  refine ⟨back, hback, ?_⟩
  rintro (a | b)
  · rfl
  · have hh : N.occ hμ J hJ (jt (.inr b)) = f.mapOcc (dst (p b)) := by
      change N.occ hμ J hJ (SupportTerm.along slot (dstTerm (p b))) =
        arr.mapOcc (chart.mapOcc (dst (p b)))
      exact (((N.atLevel hμ).pushOcc_term slot hI hJ _ _).symm.trans
        (congrArg ((N.atLevel hμ).pushOcc slot hI hJ) (hrep _))).trans
          ((N.atLevel hμ).occMap_arrow_eq_pushOcc slot hI hJ arr hact _).symm
    exact (hfix (p b)).trans (congrArg back.mapOcc hh.symm)

/-- One successor placement with whole-base type control on the old tests of
size at most `κ`. The old readings may also include the mark, previous placements
and entries to be fixed. Only the chosen fragments, not the entire base `C`,
are passed to compact placement. -/
theorem infra_85_place_isolated_tests {fs : W.template.FiniteSupport}
   (N : NaturalPresentation W fs (fun J _ => IsPadded J))
   {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {C T B : W.Object μ hμ}
   (cT : ObjectArrow C T) (cB : ObjectArrow C B)
   (hcT : W.permitted C T cT) (hcB : W.permitted C B cB)
   {O m α : Type u} (x : O → Occurrence K S (W.asSystem hμ T))
   (y : O → Occurrence K S (W.asSystem hμ B)) (mark : m → O)
   (v : α → Occurrence K S (W.asSystem hμ T))
   {σ κ χ : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hα : #α ≤ σ) (hσχ : σ < χ)
   (hκ : κ ≤ χ) (hm : #m ≤ χ) (hχμ : χ < μ) (hO : #O < μ) (hlim : μ.IsStrongLimit)
   (hlab : #(SigLab fs) ≤ χ) (hpow : χ ^ σ = χ)
   (hmarg : SameGaloisType (asTuple cT hcT (x ∘ mark)) (asTuple cB hcB (y ∘ mark))
     (Equiv.refl _) (Equiv.refl _))
   (hlocal : ∀ {β : Type u} (p : β → O ⊕ Occurrence K S (W.asSystem hμ C)), #β ≤ χ →
     W.DiagramEq T B (Sum.elim x cT.mapOcc ∘ p) (Sum.elim y cB.mapOcc ∘ p))
   (hfrag : ∀ (s : Set O), #s ≤ κ →
     ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ C)), #ι ≤ χ ∧
       IsIsolatingFragment (asTuple cT hcT (seqJoint (x ∘ mark)
         (seqJoint (x ∘ (Subtype.val : s → O)) v))) (Equiv.refl _) Z) :
   ∃ w : α → Occurrence K S (W.asSystem hμ B),
     (∀ a o, v a = x o → w a = y o) ∧
     ∀ {γ : Type u} (u : γ → O), #γ ≤ κ →
       SameGaloisType (asTuple cT hcT (seqJoint (x ∘ mark) (seqJoint (x ∘ u) v)))
         (asTuple cB hcB (seqJoint (y ∘ mark) (seqJoint (y ∘ u) w)))
         (Equiv.refl _) (Equiv.refl _) := by
 classical
 let Q := {s : Set O // #s ≤ κ}
 choose ι Z hι hZ using fun q : Q => hfrag q.val q.property
 let A := O ⊕ (Σ q : Q, ι q)
 let tags : A → O ⊕ Occurrence K S (W.asSystem hμ C) :=
   Sum.map id fun t => Z t.1 t.2
 let src := Sum.elim x cT.mapOcc ∘ tags
 let dst := Sum.elim y cB.mapOcc ∘ tags
 have hQ : #Q < μ := (mk_subtype_le _).trans_lt (mk_set ▸ hlim.isStrongPrelimit hO)
 have hA : #A < μ := by
   apply WorkingScheme.sum_mk_lt_of_lt hlim.aleph0_le hO
   rw [mk_sigma]
   exact (sum_le_mk_mul_iSup _).trans_lt
     (mul_lt_of_lt hlim.aleph0_le hQ ((ciSup_le' hι).trans_lt hχμ))
 obtain ⟨w, hw⟩ := infra_85_place_list N T B v src dst hinf hα hσχ hχμ hlab hpow hA
   (fun p hp => hlocal (tags ∘ p) hp)
 have hχ := hinf.trans hσχ.le
 have matchList {β : Type u} (p : β → A) (hp : #β ≤ χ) :
     ∃ f : ObjectArrow T B, W.IsStructIso T B f ∧
       (∀ a, w a = f.mapOcc (v a)) ∧ ∀ i, dst (p i) = f.mapOcc (src (p i)) := by
   have hlen := WorkingScheme.sum_mk_lt_of_lt hlim.aleph0_le
     (hα.trans_lt (hσχ.trans hχμ)) (hp.trans_lt hχμ)
   obtain ⟨f, hf, he⟩ := (W.diagram_iso T B _ _ hlen).1 (hw p hp)
   exact ⟨f, hf, fun a => he (.inl a), fun i => he (.inr i)⟩
 refine ⟨w, ?_, ?_⟩
 · intro a o hao
   obtain ⟨f, -, hv, ho⟩ := matchList (fun _ : PUnit.{u+1} => .inl o)
     (by simpa using one_le_aleph0.trans hχ)
   exact (hv a).trans ((congrArg f.mapOcc hao).trans (ho PUnit.unit).symm)
 · intro γ u hu
   let q : Q := ⟨Set.range u, mk_range_le.trans hu⟩
   let par : (m ⊕ q.val) ⊕ ι q → A :=
     Sum.elim (Sum.elim (Sum.inl ∘ mark) (Sum.inl ∘ Subtype.val)) (fun z => .inr ⟨q, z⟩)
   have hp : #((m ⊕ q.val) ⊕ ι q) ≤ χ := by
     simp only [mk_sum, lift_id]
     exact add_le_of_le hχ (add_le_of_le hχ hm (q.property.trans hκ)) (hι q)
   obtain ⟨f, hf, hv, he⟩ := matchList par hp
   let target := asTuple cB hcB (seqJoint (y ∘ mark)
     (seqJoint (y ∘ (Subtype.val : q.val → O)) w))
   have hg := (hZ q).2 target (Equiv.refl _) rfl hmarg (by
     apply (W.diagram_iso T B _ _ ?_).2
     · refine ⟨f, hf, ?_⟩
       rintro ((k | (i | a)) | z)
       · exact he (.inl (.inl k))
       · exact he (.inl (.inr i))
       · exact hv a
       · exact he (.inr z)
     · simp only [mk_sum, lift_id]
       exact (add_le_of_le hχ (add_le_of_le hχ hm
         (add_le_of_le hχ (q.property.trans hκ) (hα.trans hσχ.le))) (hι q)).trans_lt hχμ)
   obtain ⟨ρ, hρ, H, iT, iB, hiT, hiB, hbase, hval⟩ := hg
   refine ⟨ρ, hρ, H, iT, iB, hiT, hiB, hbase, ?_⟩
   rintro (k | (i | a))
   · exact hval (.inl k)
   · exact hval (.inr (.inl ⟨u i, Set.mem_range_self i⟩))
   · exact hval (.inr (.inr a))

end AEC
