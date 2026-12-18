/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84RawQuestionChart

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-446
- step: Extract a bounded separating test from the questioned disagreement.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

private theorem match_at_level {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} (hlev : ν = μ)
    {β : Type u} (x : β → Occurrence K S (W.asSystem hμ X))
    (y : β → Occurrence K S (W.asSystem hν Y)) (hβ : #β < μ)
    (hd : W.DiagramEq (X := X) (Y := Y) x y) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      W.permitted (X := X) (Y := Y) f ∧ ∀ i, f.mapOcc (x i) = y i := by
  subst ν
  obtain ⟨f, hf, he⟩ := (W.diagram_iso X Y x y hβ).mp hd
  exact ⟨f, W.structural_iso _ _ _ hf, fun i => (he i).symm⟩

/-- In a chart already matching the whole designated parameter list, place a
candidate once. The same placement now interprets every bounded subquery. -/
private theorem place_candidate {D : Lemma83Data W P} (C : D.StripLanguage)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (slot : I ↪o J) (hJ : #J ∈ D.T) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} (hlev : (D.val J hJ).μ = μ)
    {E α : Type u} (term : E → SupportTerm _ (D.stripArity C.fs) I)
    (x : E → Occurrence K S (W.asSystem hμ X)) (hx : #E < μ)
    (hd : W.DiagramEq (X := X) (Y := (D.val J hJ).Y) x
      (fun i => D.stripOcc C.fs hJ (SupportTerm.along slot (term i))))
    (v : α → Occurrence K S (W.asSystem hμ X)) :
    ∃ t : α → SupportTerm _ (D.stripArity C.fs) J,
      ∀ {β : Type u} (par : β → E), #(α ⊕ β) < μ →
        W.DiagramEq (X := X) (Y := (D.val J hJ).Y) (Sum.elim v (x ∘ par))
          (D.stripOcc C.fs hJ ∘ (⟨J, slot, t⟩ : Placement _ _ I α).joint (term ∘ par)) := by
  obtain ⟨f, hf, he⟩ := match_at_level hlev _ _ hx hd
  choose t ht using fun a => D.stripOcc_surjective C.fs hJ (f.mapOcc (v a))
  refine ⟨t, fun {β} par hlen => ?_⟩
  have h := W.diagram_preserved X _ f hf (Sum.elim v (x ∘ par)) hlen (hlev ▸ hlen)
  apply infra_613s_diagramEq_of_eq h (fun _ => rfl)
  rintro (a | b)
  · exact (ht a).symm
  · exact he (par b)

private theorem small_test_of_readings [CategoricalUnbounded K]
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (D : Lemma83Data W P) (C : D.StripLanguage) {g : Cardinal.{u} → Cardinal.{u}}
    (hg : C.rel.DesignatedTester (D.stripParts C.fs) g)
    (F : Infra84Frame W P) (B : Infra84Built F) (hD : B.D = D)
    (hs : B.HasTemplateStep) (hc : B.Compares) (hμ : F.μ ∈ D.T)
    (h0 : ℵ₀ < F.ν) (hlab : #(D.StripLabel C.fs) < F.ν)
    {σ : Cardinal.{u}} (hinf : ℵ₀ ≤ σ) (hσ : σ < F.ν) (hb : g σ < F.ν)
    {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
    (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')) (hα : #α ≤ σ)
    (hdis : ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
      (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC)) :
    Nonempty (Infra84QuestionedSmallTest (g σ) F B v v') := by
  classical
  subst D
  let _ := B.linH'; let _ := B.wfH'; let _ := B.neH'
  obtain ⟨z, hz⟩ := infra_84_questioned_C_factor_general B
  obtain ⟨I, linI, wfI, neI, slot, κ, hκ, hE, r, q, hr, hq⟩ :=
    infra_84_raw_question_readings B C hs hlab h0 z
  let E := {t : SupportTerm _ (B.D.stripArity C.fs) I // Designated (B.D.stripParts C.fs) κ t}
  let J := B.H' ⊕ₗ F.μ.ord.ToType
  let pad := sumLexEmbedLeftIncl B.H' F.μ.ord.ToType
  have hJ : #J = F.μ := by
    change #(B.H' ⊕ F.μ.ord.ToType) = _
    rw [mk_sum, lift_id, lift_id, mk_ord_toType, B.hcardH']
    exact add_eq_right (W.eligible_infinite _ F.hμ) F.hνμ.le
  have hm : #J ∈ B.D.T := hJ ▸ hμ
  have hlev := ((B.D.values J hm).1.trans hJ)
  let t := fun i : E => SupportTerm.along slot i.val
  have hνlen : #E < #B.H' := B.hcardH' ▸ hE
  have hμlen : #E < #J := hJ ▸ hE.trans F.hνμ
  have hrefl := (C.diagram B.hH' B.hH' t t hνlen hνlen).mpr (W.diagram_refl _ _)
  have halong := C.rel.along t t (OrderIso.refl B.H').toOrderEmbedding pad hrefl
  simp only [SupportTerm.along_refl] at halong
  have hpad := (C.diagram B.hH' hm _ _ hνlen hμlen).mp halong
  have hraw := infra_613s_diagramEq_of_eq hpad (fun i => (hr i).symm) (fun _ => rfl)
  have hboth := B.tagged_raw_diagrams hpack hTA hc r hE
  let f := slot.trans pad
  obtain ⟨tv, hv⟩ := place_candidate C f hm hlev (Subtype.val : E → _) (B.readT ∘ r)
    (hE.trans F.hνμ) (W.diagram_trans _ _ _ _ _ _ hboth.1 hraw) v
  obtain ⟨tv', hv'⟩ := place_candidate C f hm hlev (Subtype.val : E → _) (B.readT' ∘ r)
    (hE.trans F.hνμ) (W.diagram_trans _ _ _ _ _ _ hboth.2 hraw) v'
  let p : Placement _ _ I α := ⟨J, f, tv⟩
  let p' : Placement _ _ I α := ⟨J, f, tv'⟩
  have interpret {β : Type u} (par : β → E) (hlen : #(α ⊕ β) < F.μ) :
      C.rel.R (p.joint (Subtype.val ∘ par)) (p'.joint (Subtype.val ∘ par)) ↔
      W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (Sum.elim v ((B.readT ∘ r) ∘ par)) (Sum.elim v' ((B.readT' ∘ r) ∘ par)) := by
    have hd := C.diagram hm hm (p.joint (Subtype.val ∘ par)) (p'.joint (Subtype.val ∘ par))
      (hJ ▸ hlen) (hJ ▸ hlen)
    have hl := hv par hlen
    have hh := hv' par hlen
    exact ⟨fun h => W.diagram_trans _ _ _ _ _ _ hl
      (W.diagram_trans _ _ _ _ _ _ (hd.mp h) (W.diagram_symm _ _ _ _ hh)),
      fun h => hd.mpr (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hl)
        (W.diagram_trans _ _ _ _ _ _ h hh))⟩
  have len {β : Type u} (hβ : #β < F.ν) : #(α ⊕ β) < F.μ := by
    simpa only [mk_sum, lift_id] using
      (add_lt_of_lt h0.le (hα.trans_lt hσ) hβ).trans F.hνμ
  by_contra hn
  apply hdis
  have hall : C.rel.AgreeOnTerms p p' {t | Designated (B.D.stripParts C.fs) κ t} := by
    apply hg κ hκ σ hinf hα p p'
    intro Y hY hcard β par hp
    let ys : Y → E := fun y => ⟨y.val, hY y.val y.property⟩
    obtain ⟨L, R, u, a, e, he⟩ := infra84_split_tags (r ∘ ys)
    have hbound : #L + #R ≤ g σ := by simpa using (mk_congr e ▸ hcard : #(L ⊕ R) ≤ g σ)
    have hag : W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v u (B.jAH.mapOcc ∘ a)) (F.candT' v' u (B.jAH.mapOcc ∘ a)) :=
      by_contra fun h => hn ⟨⟨L, R, u, a, hbound, h⟩⟩
    have hsub := W.diagramEq_precomp _ _ _ _ (Sum.map (id : α → α) e)
      (Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩) hag
    have hy := (interpret ys (len (hcard.trans_lt hb))).mpr (by
      apply infra_613s_diagramEq_of_eq hsub <;> rintro (i | j)
      · rfl
      · change _ = B.readT ((r ∘ ys) j)
        rw [he, Sum.map_inr]; cases e j <;> rfl
      · rfl
      · change _ = B.readT' ((r ∘ ys) j)
        rw [he, Sum.map_inr]; cases e j <;> rfl)
    have h := C.rel.reindex _ _ (Sum.map (id : α → α) (fun b => (⟨par b, hp b⟩ : Y))) hy
    convert h using 1 <;> (funext i; cases i <;> rfl)
  have hqcard : #(F.questU ⊕ F.questC) < F.ν := by simpa using F.hquest
  have h := (interpret q (len hqcard)).mp (hall (Subtype.val ∘ q) (fun i => (q i).property))
  apply infra_613s_diagramEq_of_eq h <;> rintro (i | (j | k))
  · rfl
  · change B.readT (r (q _)) = _
    rw [hq]; rfl
  · change B.readT (r (q _)) = _
    rw [hq]; exact congrArg F.cT.mapOcc (hz k).symm
  · rfl
  · change B.readT' (r (q _)) = _
    rw [hq]; rfl
  · change B.readT' (r (q _)) = _
    rw [hq]; exact congrArg F.cT'.mapOcc (hz k).symm

/-- First extract one bounded test in the two layout segments (aec.tex 3414–3416). The bound is
the paper's `k(σ)`: it is chosen on a tail before the frame, the built layout `B`, and the
candidates, so it does not depend on `H`, `H'`, `V` or the objects, and `ν` is closed under it
("Close ν under the testing and placement costs for this fixed layout"). The layout `B` is the one
of the paper's proof: it satisfies the comparison clauses `Infra84Built.Compares` (aec.tex
3411–3413, "Lemma 7.2 determines its joint type"), which is what relates the diagrams in `T`, `T'`
to the layout. If the candidates disagree on the questioned test, whose `C`-part is covered by the
layout (`B.hcover`), they disagree on a test with first part in `U` and second part in the built
`A_{H'}` (read in `C` through `B.jAH`), of size at most `k ν σ`. -/
theorem infra_84_questioned_small_test_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S)
    {P : StationaryPrescription K S W} {DD : DistinguishedData W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {source : Infra84TailData W P DD} (layout : Infra84LayoutTail W P source) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧ T ⊆ layout.T ∧
      ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
        ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
          ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
            ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
              (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')), #α ≤ σ →
              ∀ (B : Infra84Built F), B.D = layout.D →
                Infra84Built.HasTemplateStep B → B.Compares →
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
                Nonempty (Infra84QuestionedSmallTest (k ν σ) F B v v') := by
  obtain ⟨C⟩ := layout.language
  obtain ⟨g, -, -, hg⟩ := C.rel.exists_designatedTester (layout.D.stripParts C.fs)
  let R := eligibleTail layout.T (Order.succ #(layout.D.StripLabel C.fs))
  have hR := layout.eligible.tail (Order.succ #(layout.D.StripLabel C.fs))
  obtain ⟨Cl⟩ := general_levelClosure W hpack R hR
  obtain ⟨T, hT, hsub, hclosed⟩ := General.infra_general_tail_closed_under_subclass hR Cl g
  have hTR {μ} (hμ : μ ∈ T) : μ ∈ R := (hsub hμ).1
  refine ⟨T, hT, fun _ h => (hTR h).1, fun _ σ => g (max σ ℵ₀), ?_⟩
  intro ν hν σ hσ
  have hs := max_lt hσ (hclosed ν hν).1
  have hb := (hclosed ν hν).2 _ (le_max_right σ ℵ₀) hs
  refine ⟨hb, ?_⟩
  intro F hF hμ α v v' hα B hD hstep hc hdis
  subst ν
  exact small_test_of_readings hpack hTA layout.D C hg F B hD hstep hc
    (layout.template_subset (hTR hμ).1) (hclosed _ hν).1 ((Order.lt_succ _).trans_le (hTR hν).2)
    (le_max_right _ _) hs hb v v' (hα.trans (le_max_left _ _)) hdis

end
end AEC
