/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.LayoutTestingBound
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbLevels
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbShrink
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbClose
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbPatternStrip
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbRealize
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbExtend
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part6AbTermsCard

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:342-349
- step: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform
  level.
- excerpt: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform
  level. Let V ⊆ J be a convex substrip of cardinality µ. Let B ⊆ E(J) be a permitted parameter
  layout, with chosen representations of all its entries using positions in J \ V. Include the
  fixed point data among these represented parameters.
- note: INTERPRETATION (Dec 15): restated to the quoted text (aec.tex 4832): the parameters are a
  permitted layout B with chosen representations q0 in J minus V, entering through its testing
  bound (LayoutTestingBound, aec.tex 4750, 4756 "Choose a bounded test cardinal χ < µ at least the
  tuple length and the testing bound for this permitted layout", 4766 "its testing bound gives
  equality on every bounded test"); the level class may depend on that bound; the conclusion is
  over every bounded list from B at infinite bounds. The former form quantified over every list of
  terms avoiding V, which no testing bound covers when J minus V is not well-ordered. Pointedness
  of E(J) is not represented: the proof uses the point only as one more fixed parameter of B (4756
  "S ... containing the supports of the fixed old entries and the point"), and in Theorem 12.2 the
  point data lie in the boundary layout.
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_6_ab_levels` (sufficiently
  closed levels), `infra_12_6_ab_side`, `infra_12_6_ab_shrink` (4756 shrink J*),
  `infra_12_6_ab_close` (4756 Lemma 6.14), `infra_12_6_ab_pattern`, `infra_12_6_ab_pattern_strip`
  (4762 joint order patterns), `infra_12_6_ab_realize` (4760 realization in E(S ∪ V)),
  `infra_12_6_ab_extend` (4766 testing bound), `infra_12_6_ab_terms_card` (4760, added later:
  REPAIR OF STUB DECOMPOSITION); this theorem is the assembly. INTERPRETATION (Dec 15):
  `[CategoricalUnbounded K]` added to Lemma 12.6 and its chain (`infra_12_6_above`,
  `infra_12_6_remaining`, `infra_12_6_assemble`, `lemma_12_6`): it is the paper's standing
  hypothesis (aec.tex 519 "it suffices to fix one AEC K categorical in unboundedly many
  cardinals"), needed for the categoricity of the sufficiently closed level µ used by the
  saturation step (4760); the only caller (`infra_12_2_fw_realize`) already has it.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∀ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u},
      EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {B : Type u} (q0 : B → SupportTerm E.lab E.arity J), (∀ b a, (q0 b).pos a ∉ V) →
        LayoutTestingBound K E D q0 μ g →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z (fun k => q0 (q k)))
                  (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) := by
  classical
  intro g
  obtain ⟨T, hT, hTp⟩ := infra_12_6_ab_levels K D g
  refine ⟨T, hT, ?_⟩
  intro μ hμ J Jstar _ _ _ _ incl V hJ hVc hVμ B q0 hq0V hLTB α σ hασ hσμ zStar old hold
  obtain ⟨hls, hal, hcat, ht, h2μ, hgμ⟩ := hTp μ hμ
  have hμinf : aleph0 ≤ μ := hal.le
  obtain ⟨σ', hσ'def⟩ : ∃ σ', σ' = max σ aleph0 := ⟨_, rfl⟩
  have hσ'inf : aleph0 ≤ σ' := hσ'def ▸ le_max_right _ _
  have hσ'μ : σ' < μ := hσ'def ▸ max_lt hσμ hal
  have hα' : #α ≤ σ' := hσ'def ▸ hασ.trans (le_max_left _ _)
  have h0μ : (0 : Cardinal.{u}) < μ := lt_of_le_of_lt bot_le hal
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = σ' + g σ' 0 := ⟨_, rfl⟩
  have hχinf : aleph0 ≤ χ := hχdef ▸ hσ'inf.trans le_self_add
  have hχμ : χ < μ := hχdef ▸ Cardinal.add_lt_of_lt hμinf hσ'μ (hgμ σ' 0 hσ'μ h0μ)
  have hσ'χ : σ' ≤ χ := hχdef ▸ le_self_add
  -- the supporting positions T* of z*
  let τ := Σ i, Fin (E.arity (zStar i).label)
  let Tstar : τ → Jstar := fun x => (zStar x.1).pos x.2
  have hτ : #τ ≤ χ := by
    have h1 : #τ ≤ #(α × ULift.{u} ℕ) := Cardinal.mk_le_of_injective
      (f := fun x : τ => (x.1, ULift.up (x.2 : ℕ))) (by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, ULift.up.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
    have h2 : #(α × ULift.{u} ℕ) = #α * aleph0 := by simp
    rw [h2] at h1
    exact h1.trans ((mul_le_mul' hα' le_rfl).trans
      ((Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne').le.trans hσ'χ))
  -- the retained old entries and their supports S0
  have hold' : ∀ i : old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
      zStar i = SupportTerm.along incl t := fun i => hold i.val i.property
  choose tOld htOldV htOld using hold'
  let S0 : Set J := ⋃ i : old, termSupport (tOld i)
  have hS0 : #S0 ≤ χ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have hfin : ∀ i : old, #↥(termSupport (tOld i)) ≤ aleph0 := fun i =>
      (Set.finite_range _).mk_lt_aleph0.le
    calc #old * ⨆ i, #↥(termSupport (tOld i)) ≤ σ' * aleph0 :=
          mul_le_mul' ((Cardinal.mk_subtype_le _).trans hα') (ciSup_le' hfin)
      _ = σ' := Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne'
      _ ≤ χ := hσ'χ
  have hS0V : ∀ x ∈ S0, x ∉ V := by
    intro x hx
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
    exact htOldV i a
  -- support closure (Lemma 6.14)
  obtain ⟨S, hS0S, hSV, hScard, hmove⟩ :=
    infra_12_6_ab_close incl hVc χ χ hχinf le_rfl Tstar hτ S0 hS0 hS0V
  have hSμ : #S < μ := hScard.trans_lt (h2μ χ hχμ)
  -- the presentations E(S ∪ V) and E(J*')
  let W : Set J := S ∪ V
  have hWμ : #W = μ := le_antisymm
    ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hμinf hSμ.le hVμ.le))
    (hVμ ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_right)
  have hVne : Nonempty V := Cardinal.mk_ne_zero_iff.mp (hVμ ▸ h0μ.ne')
  have : Nonempty W := ⟨⟨hVne.some.val, Or.inr hVne.some.property⟩⟩
  let J' : Set Jstar := Set.range incl ∪ tupleSupport zStar
  have : Nonempty J' := ⟨⟨incl (Classical.arbitrary J), Or.inl ⟨_, rfl⟩⟩⟩
  have hJ' : #J' = μ := infra_12_6_ab_shrink incl zStar hJ hμinf (hασ.trans hσμ.le)
  let e : W ↪o J' := OrderEmbedding.ofStrictMono (fun x => ⟨incl x.val, Or.inl ⟨x.val, rfl⟩⟩)
    (fun a b h => incl.strictMono h)
  have hEW : Model.card (E.obj W) = μ := orderPresentation_obj_card E hWμ hls.le hμinf
  have hEJ' : Model.card (E.obj J') = μ := orderPresentation_obj_card E hJ' hls.le hμinf
  let iS : S ↪o W := OrderEmbedding.ofStrictMono (fun x => ⟨x.val, Or.inl x.property⟩)
    (fun a b h => h)
  let iW : W ↪o J := OrderEmbedding.subtype (· ∈ W)
  let γ := SupportTerm E.lab E.arity S
  let w : γ → SupportTerm E.lab E.arity W := fun j => SupportTerm.along iS j
  have hγ : #γ < μ := by
    refine (infra_12_6_ab_terms_card (lab := E.lab) (arity := E.arity) (X := S)).trans_lt ?_
    have hlab : #E.lab < μ := (E.lab_small.trans_eq E.ell_eq).trans_lt hls
    exact max_lt (max_lt hlab hSμ) hal
  have hsub : ∀ i, termSupport (zStar i) ⊆ J' := fun i =>
    (termSupport_subset_tupleSupport zStar i).trans Set.subset_union_right
  let zS' : α → SupportTerm E.lab E.arity J' := fun i => (zStar i).restrict J' (hsub i)
  obtain ⟨κr, hκrdef⟩ : ∃ κr, κr = #(α ⊕ γ) + aleph0 := ⟨_, rfl⟩
  have hκr : #(α ⊕ γ) ≤ κr := hκrdef ▸ le_self_add
  have hκrinf : aleph0 ≤ κr := hκrdef ▸ le_add_self
  have hκrμ : κr < μ := by
    rw [hκrdef, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμinf
      (Cardinal.add_lt_of_lt hμinf (hασ.trans_lt hσμ) hγ) hal
  obtain ⟨z', hz'ret, hz'⟩ :=
    infra_12_6_ab_realize K E D e hcat hEW hEJ' w zS' κr hκr hκrinf (ht κr hκrμ).le
  let z : α → SupportTerm E.lab E.arity J := fun i => SupportTerm.along iW (z' i)
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    have hsubS : termSupport (tOld ⟨i, hi⟩) ⊆ S := fun x hx =>
      hS0S (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
    have key : ∀ (s : SupportTerm E.lab E.arity Jstar) (t : SupportTerm E.lab E.arity J)
        (hs : termSupport s ⊆ J') (ht : termSupport t ⊆ S), s = SupportTerm.along incl t →
        s.restrict J' hs = SupportTerm.along e (w (t.restrict S ht)) := by
      rintro s t hs ht rfl
      rfl
    have h1 := hz'ret i _ (key _ _ (hsub i) hsubS (htOld ⟨i, hi⟩))
    have h2 : z i = tOld ⟨i, hi⟩ := by
      change SupportTerm.along iW (z' i) = _
      rw [h1]
      rfl
    rw [h2]
    exact htOld ⟨i, hi⟩
  · intro ι q κ hq hκ hκμ
    have hsig : ∀ {β : Type u} (f : β → ℕ), #(Σ b, Fin (f b)) ≤ #β * aleph0 := fun {β} f => by
      have h1 : #(Σ b, Fin (f b)) ≤ #(β × ULift.{u} ℕ) := Cardinal.mk_le_of_injective
        (f := fun x => (x.1, ULift.up (x.2 : ℕ))) (by
          rintro ⟨i, a⟩ ⟨j, b⟩ h
          simp only [Prod.mk.injEq, ULift.up.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
      have h2 : #(β × ULift.{u} ℕ) = #β * aleph0 := by simp
      exact h1.trans h2.le
    have hsmall : ∀ {ι' : Type u} (q' : ι' → B), #ι' ≤ g σ' 0 → ∀ (h : #(α ⊕ ι') ≤ σ' + g σ' 0),
        SameNaturalDiagram K E D (σ' + g σ' 0) h
          (Sum.elim (fun i => SupportTerm.along incl (z i))
            (fun k => SupportTerm.along incl (q0 (q' k))))
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q' k)))) := by
      intro ι' q' hq' hsz
      subst hχdef
      let r : ι' → SupportTerm E.lab E.arity J := fun k => q0 (q' k)
      have hrV : ∀ k b, (r k).pos b ∉ V := fun k b => hq0V _ b
      let ρ := Σ k, Fin (E.arity (r k).label)
      let qpos : ρ → J := fun x => (r x.1).pos x.2
      have hρ : #ρ ≤ σ' + g σ' 0 := (hsig _).trans ((mul_le_mul' (hq'.trans le_add_self)
        le_rfl).trans
        (Cardinal.mul_eq_left hχinf hχinf Cardinal.aleph0_pos.ne').le)
      let ιp := {x : Σ i, Fin (E.arity (z i).label) // (z x.1).pos x.2 ∈ S}
      let p : ιp → J := fun x => (z x.val.1).pos x.val.2
      have hιp : #ιp ≤ σ' + g σ' 0 := (Cardinal.mk_subtype_le _).trans ((hsig _).trans
        ((mul_le_mul' hα' le_rfl).trans
          ((Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne').le.trans hσ'χ)))
      obtain ⟨qpos', hq'S, hsame, hside⟩ := hmove hιp p (fun x => x.property) hρ qpos (fun x =>
        hrV x.1 x.2)
      let pos' : ∀ k, Fin (E.arity (r k).label) → J := fun k b => qpos' ⟨k, b⟩
      have hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c) := fun k b l c => by
        have h := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inr ⟨l, c⟩)
        simpa [incl.lt_iff_lt] using h
      have hmono : ∀ k, StrictMono (pos' k) := fun k a b hab =>
        (hrr k a k b).1 ((r k).increasing hab)
      have hsz' : #(α ⊕ ι') ≤ σ' + g σ' 0 := hsz
      have hA := infra_12_6_ab_pattern_strip K E D V S hVc z (fun i a =>
        ((z' i).pos a).property) r hrV pos'
        hmono (fun k b => hSV _ (hq'S _)) (fun i a k b hiS => by
          have h1 := hsame.2 (Sum.inl (Sum.inl ⟨⟨i, a⟩, hiS⟩)) (Sum.inr ⟨k, b⟩)
          have h2 := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inl (Sum.inl ⟨⟨i, a⟩, hiS⟩))
          simp only [Sum.elim_inl, Sum.elim_inr, incl.lt_iff_lt] at h1 h2
          exact ⟨h1, h2⟩) hrr (fun k b => hside ⟨k, b⟩) _ hsz'
      have hC := infra_12_6_ab_pattern K E D (I := Jstar) zStar (fun k =>
        SupportTerm.along incl (r k))
        (fun k b => incl (pos' k b)) (fun k => incl.strictMono.comp (hmono k)) (fun i a k b => by
          have h1 := hsame.2 (Sum.inl (Sum.inr ⟨i, a⟩)) (Sum.inr ⟨k, b⟩)
          have h2 := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inl (Sum.inr ⟨i, a⟩))
          simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
          exact ⟨h1, h2⟩) (fun k b l c => by
          simp only [SupportTerm.along, incl.lt_iff_lt]
          exact hrr k b l c) _ hsz'
      let jk : ι' → γ := fun k => ⟨(r k).label, fun b => ⟨pos' k b, hq'S _⟩, fun a b hab =>
        hmono k hab⟩
      have hB0 := (SameNaturalDiagram.relevel hκrinf hχinf hz' hsz' (Sum.map id jk)).along hχinf iW
        (OrderEmbedding.subtype (· ∈ J'))
      have hB : SameNaturalDiagram K E D (σ' + g σ' 0) hsz'
          (Sum.elim z (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity J)))
          (Sum.elim zStar (fun k => (⟨(r k).label, fun b => incl (pos' k b),
            incl.strictMono.comp (hmono k)⟩ : SupportTerm E.lab E.arity Jstar))) := by
        convert hB0 using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
      have hAB := SameNaturalDiagram.trans hχinf hA hB
      have hABC := SameNaturalDiagram.trans hχinf hAB (sameNaturalDiagram_symm E D hC)
      have hfin := hABC.along hχinf incl (OrderIso.refl Jstar).toOrderEmbedding
      convert hfin using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
    have hext := infra_12_6_ab_extend K E D q0 hLTB incl σ' hσ'inf hα' hσ'μ
      (fun i => SupportTerm.along incl (z i)) zStar hsmall q κ hq hκ hκμ
    have h3 : SameNaturalDiagram K E D κ hq
        (fun a => SupportTerm.along incl (Sum.elim z (fun k => q0 (q k)) a))
        (fun a => SupportTerm.along (OrderIso.refl Jstar).toOrderEmbedding
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k))) a)) := by
      convert hext using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
    exact (sameNaturalDiagram_along_iff (K := K) (E := E) (D := D)
      (t := Sum.elim z (fun k => q0 (q k)))
      (s := Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) hκ incl
      (OrderIso.refl Jstar).toOrderEmbedding).mp h3

end
end AEC
