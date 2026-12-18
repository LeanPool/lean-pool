/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84QuestionedSmallTestSupportGeneral

/-! # Infra84 raw question chart -/

@[expose] public section

namespace AEC

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W} {F : Infra84Frame W P}

namespace Infra84Built

variable (B : Infra84Built F)

/-- Query occurrences tagged by whether they come from the original upper object or the layout
base. -/
abbrev Tag := Occurrence K S (W.asSystem F.M.hμ F.M.Y) ⊕ Occurrence K S (W.asSystem B.base.hμ B.AH)
/-- Read a tagged query in the upper object of the underlying layout. -/
abbrev readRaw : B.Tag → Occurrence K S (W.asSystem B.base.hμ B.base.Y) :=
  Sum.elim (B.presIso.onY.comp B.step.onY).mapOcc B.base.incl.mapOcc
/-- Read a tagged query in the first comparison target. -/
abbrev readT : B.Tag → Occurrence K S (W.asSystem F.hμ F.Tt) :=
  Sum.elim F.uT.mapOcc (F.cT.mapOcc ∘ B.jAH.mapOcc)
/-- Read a tagged query in the second comparison target. -/
abbrev readT' : B.Tag → Occurrence K S (W.asSystem F.hμ F.Tt') :=
  Sum.elim (F.uT'.mapOcc ∘ F.iso.onY.mapOcc) (F.cT'.mapOcc ∘ B.jAH.mapOcc)

end Infra84Built

/-- Split the indices, not the range: equal occurrences and repetitions are retained. -/
theorem infra84_split_tags {U A β : Type u} (r : β → U ⊕ A) :
    ∃ (L R : Type u) (u : L → U) (z : R → A) (e : β ≃ L ⊕ R),
      ∀ i, r i = Sum.map u z (e i) := by
  classical
  let p := fun i => (r i).isLeft = true
  let e := Equiv.sumCompl p
  let u := fun i : Subtype p => (r i.val).getLeft i.property
  let z := fun i : {i // ¬p i} => (r i.val).getRight (by
    have h := i.property
    change ¬ (r i.val).isLeft = true at h
    generalize r i.val = s at h ⊢
    cases s <;> simp_all)
  refine ⟨_, _, u, z, e.symm, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  cases j with
  | inl j => exact (Sum.inl_getLeft _ _).symm
  | inr j => exact (Sum.inr_getRight _ _).symm

/-- Bounded parameter readings agree with the raw host in both ambients. Strip
the mark only after comparing the joint lists; no pointwise equality of layout maps is needed. -/
theorem Infra84Built.tagged_raw_diagrams [CategoricalUnbounded K] (B : Infra84Built F)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral) (hc : B.Compares)
    {β : Type u} (r : β → B.Tag) (hβ : #β < F.ν) :
    W.DiagramEq (X := F.Tt) (Y := B.base.Y) (B.readT ∘ r) (B.readRaw ∘ r) ∧
    W.DiagramEq (X := F.Tt') (Y := B.base.Y) (B.readT' ∘ r) (B.readRaw ∘ r) := by
  obtain ⟨L, R, u, z, e, he⟩ := infra84_split_tags r
  have hsum : #L + #R < F.ν := by simpa using (mk_congr e ▸ hβ : #(L ⊕ R) < F.ν)
  have hL := (self_le_add_right _ _).trans_lt hsum
  have hR := (self_le_add_left _ _).trans_lt hsum
  have hraw := infra_84_bounded_raw_layout_transfer hpack hTA B u hL z hR
  have hback := W.diagram_symm _ _ _ _ hraw
  have hd := hc u hL z hR
  let f : β → (L ⊕ F.M.bIdx) ⊕ R := Sum.map Sum.inl id ∘ e
  have hinj : Function.Injective f :=
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩).comp e.injective
  constructor
  · have h := W.diagramEq_precomp _ _ _ _ f hinj (W.diagram_trans _ _ _ _ _ _ hd.2.2.1 hback)
    apply infra_613s_diagramEq_of_eq h <;> intro i <;> simp only [Function.comp_apply, he i, f]
      <;> cases e i <;> rfl
  · have h := W.diagramEq_precomp _ _ _ _ f hinj (W.diagram_trans _ _ _ _ _ _ hd.2.2.2 hback)
    apply infra_613s_diagramEq_of_eq h <;> intro i <;> simp only [Function.comp_apply, he i, f]
      <;> cases e i <;> rfl

private theorem strip_colour (B : Infra84Built F) :
    let _ := B.linH'; let _ := B.linH
    ∃ c : B.H' → Fin 2, Monotone c ∧ ∀ x, c x = 0 ↔ x ∈ Set.range B.stripEmb := by
  let _ := B.linH'; let _ := B.linH
  let side : stripAppend B.H (RetFiber F.M.μ) → Fin 2 :=
    fun x => (ofLex x).elim (fun _ => 0) (fun _ => 1)
  have hm : Monotone side := by
    intro x y
    change toLex (ofLex x) ≤ toLex (ofLex y) →
      (ofLex x).elim (fun _ => (0 : Fin 2)) (fun _ => 1) ≤
      (ofLex y).elim (fun _ => (0 : Fin 2)) (fun _ => 1)
    generalize ofLex x = a; generalize ofLex y = b
    cases a <;> cases b <;> intro h <;> simp only [Sum.elim_inl, Sum.elim_inr]
      <;> first | decide | exact (Sum.Lex.not_inr_le_inl h).elim
  refine ⟨side ∘ B.stripDecomp, hm.comp B.stripDecomp.monotone, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    change (ofLex (B.stripDecomp x)).elim _ _ = 0 at hx
    cases he : ofLex (B.stripDecomp x) with
    | inl i =>
      refine ⟨i, B.stripDecomp.injective ?_⟩
      rw [B.stripEmb_decomp]
      exact congrArg toLex he.symm
    | inr i => simp [he] at hx
  · rintro ⟨i, rfl⟩
    simp only [Function.comp_apply, B.stripEmb_decomp]; rfl

private theorem tag_ext (B : Infra84Built F) {x y : B.Tag}
    (hk : x.isLeft = y.isLeft) (he : B.readRaw x = B.readRaw y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl ((B.presIso.onY.comp B.step.onY).mapOcc_injective he)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (B.base.incl.mapOcc_injective he)

/-- In the full raw chart, designated terms have tagged readings and every tagged
entry has a designated representative. The sort of the label fixes the tag even
when the two raw arrows have overlapping images. -/
private theorem full_raw_readings (B : Infra84Built F) (C : B.D.StripLanguage)
    (hs : B.HasTemplateStep) (c : B.H' → Fin 2)
    (hcol : ∀ x, c x = 0 ↔ x ∈ Set.range B.stripEmb) :
    let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
    let term := SupportTerm _ (B.D.stripArity C.fs) B.H'
    let ok := fun (x : B.Tag) (t : term) =>
      x.isLeft = t.label.1.isRight ∧ B.readRaw x = B.D.stripOcc C.fs B.hH' t
    (∀ t : term, Designated (B.D.stripParts C.fs) c t → ∃ x, ok x t) ∧
      ∀ x, ∃ t : term, Designated (B.D.stripParts C.fs) c t ∧ ok x t := by
  let _ := B.linH; let _ := B.wfH; let _ := B.neH
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  dsimp only
  have ranges := infra84_canonical_two_leg_ranges B.D B.hH B.hH' B.stripEmb
    B.presIso B.presY B.step hs.2
  constructor
  · rintro ⟨⟨v,l⟩, pos, inc⟩ ⟨part, hp, hl, hpos⟩
    cases v with
    | inl v =>
      exact ⟨.inr ⟨v, B.D.eX _ B.hH' v (C.fs.realize _ ⟨l,pos,inc⟩)⟩, rfl, rfl⟩
    | inr v =>
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · choose pre hpre using fun k => (hcol (pos k)).mp (hpos k)
        let s : SupportTerm (C.fs.Lab (Sum.inr v)) (C.fs.arity _) B.H := ⟨l, pre,
          fun i j hij => B.stripEmb.lt_iff_lt.mp (by rw [hpre, hpre]; exact inc hij)⟩
        obtain ⟨u, hu⟩ := ranges.2.1 v (C.fs.realize _ s)
        refine ⟨.inl ⟨v,u⟩, rfl, Sigma.ext rfl (heq_of_eq ?_)⟩
        change (B.presIso.onY.comp B.step.onY).onVertex v u =
          B.D.eY B.H' B.hH' v (C.fs.realize _ ⟨l,pos,inc⟩)
        apply hu.trans
        apply congrArg (B.D.eY _ B.hH' v)
        apply (C.fs.realize_map B.stripEmb _ s).trans
        exact congrArg (C.fs.realize _) (SupportTerm.ext_of_label_eq rfl hpre)
      · obtain rfl := Set.mem_singleton_iff.mp hp
        contradiction
  · rintro (⟨v,u⟩ | ⟨v,a⟩)
    · obtain ⟨y, hy⟩ := ranges.1 v u
      obtain ⟨s, rfl⟩ := C.fs.realize_surjective _ y
      refine ⟨⟨⟨Sum.inr v,s.label⟩, B.stripEmb ∘ s.pos, B.stripEmb.strictMono.comp s.increasing⟩,
        ⟨_, Set.mem_insert _ _, rfl, fun k => (hcol _).mpr ⟨s.pos k, rfl⟩⟩, rfl, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (hy.trans
        (congrArg (B.D.eY _ B.hH' v) (C.fs.realize_map B.stripEmb _ s))))
    · obtain ⟨y, hy⟩ := B.exists_AH_templateTerm v a
      obtain ⟨s, rfl⟩ := C.fs.realize_surjective _ y
      refine ⟨⟨⟨Sum.inl v,s.label⟩, s.pos, s.increasing⟩,
        ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl, fun _ => trivial⟩, rfl, ?_⟩
      exact congrArg (fun x => B.base.incl.mapOcc ⟨v,x⟩) hy.symm

/-- The local strip chart (aec.tex 3414–3415). Read *every* designated
term of one small support in the raw host, including representatives of the
given question. There are no candidates, ambient diagrams or testing bound here. -/
theorem infra_84_raw_question_readings (B : Infra84Built F) (C : B.D.StripLanguage)
    (hs : B.HasTemplateStep) (hlab : #(B.D.StripLabel C.fs) < F.ν) (h0 : ℵ₀ < F.ν)
    (z : F.questC → Occurrence K S (W.asSystem B.base.hμ B.AH)) :
    let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
      (slot : I ↪o B.H') (κ : I → Fin 2), Monotone κ ∧
      let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
      #E < F.ν ∧ ∃ (r : E → B.Tag) (q : F.questU ⊕ F.questC → E),
        (∀ t, B.readRaw (r t) = B.D.stripOcc C.fs B.hH' (SupportTerm.along slot t.val)) ∧
        ∀ i, r (q i) = Sum.map F.ZU z i := by
  classical
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  obtain ⟨c, hm, hc⟩ := strip_colour B
  obtain ⟨hread, hrep⟩ := full_raw_readings B C hs c hc
  choose s hdes hsval using fun i => hrep (Sum.map F.ZU z i)
  let I := PlacementRel.paramSupport s Set.univ
  let slot := OrderEmbedding.subtype (· ∈ I)
  let κ := c ∘ slot
  have hI : I.Nonempty := ⟨Classical.arbitrary _, Or.inl rfl⟩
  let _ : Nonempty I := hI.to_subtype
  have hlen : #(F.questU ⊕ F.questC) < F.ν := by simpa using F.hquest
  have hsize : #I < F.ν :=
    (PlacementRel.mk_paramSupport_le s (le_max_left ℵ₀ #(F.questU ⊕ F.questC))
      (by rw [mk_univ]; exact le_max_right _ _)).trans_lt (max_lt h0 hlen)
  let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
  have hE : #E < F.ν := by
    let j (t : E) : {s : SupportTerm _ (B.D.stripArity C.fs) I // termSupport s ⊆ Set.univ} :=
      ⟨t.val, Set.subset_univ _⟩
    have hj : Function.Injective j := fun _ _ h =>
      Subtype.ext (congrArg (fun t : {s : SupportTerm _ (B.D.stripArity C.fs) I //
        termSupport s ⊆ Set.univ} => t.val) h)
    have h := (mk_le_of_injective hj).trans (mk_terms_le Set.univ)
    rw [mk_univ] at h
    exact h.trans_lt (max_lt (max_lt hsize hlab) h0)
  choose r hr using fun t : E => hread (SupportTerm.along slot t.val)
    (t.property.along slot (fun _ => rfl))
  have hpos i := PlacementRel.termSupport_subset_paramSupport s (Set.mem_univ i)
  let q (i : F.questU ⊕ F.questC) : E := ⟨(s i).restrict I (hpos i), by
    obtain ⟨p, hp, hl, hk⟩ := hdes i
    exact ⟨p, hp, hl, hk⟩⟩
  refine ⟨I, inferInstance, inferInstance, inferInstance, slot, κ, hm.comp slot.monotone,
    hE, r, q, fun t => (hr t).2, fun i => ?_⟩
  have h := hr (q i)
  have hq : SupportTerm.along slot (q i).val = s i := (s i).along_restrict I (hpos i)
  rw [hq] at h
  exact tag_ext B (h.1.trans (hsval i).1.symm) (h.2.trans (hsval i).2.symm)

end AEC
