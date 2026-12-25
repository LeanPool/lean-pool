/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedC
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralCompactPlacement
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralDesignatedTesting

/-!
# The condition-(C) extension step holds at sufficiently closed levels (text.md:167-169)

"For the next list prescribe the source joint diagrams on the parameter set consisting of the
boundary images and the previous assignment. Each bounded local request ... is possible by
saturation: the parameter diagram agrees by (C). ... Apply compact placement in a well-ordered
chart of `K_i`, keeping these previous entries fixed. ... To check (C) beyond that initial
testing cardinal, pull the candidate diagrams back along `h` to the natural boundary layout of
`J`. Their local possibility there follows from the boundary diagram equality and saturation.
Lemma 6.4 compactifies these requests over this source layout, and Proposition 6.3 says that
agreement at the chosen testing bound determines all bounded comparisons."

The designated term sorts are the labels at the designated vertices `𝒱`, in one colour.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {fs : W.template.FiniteSupport}
  {Adm : ∀ (J : Type u) [LinearOrder J], Prop}

/-- A term moved along an order embedding names the image of its occurrence under the arrow
induced by that embedding, also between levels. -/
theorem General.NaturalPresentation.occ_along (N : NaturalPresentation W fs Adm)
    {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I M : Type u) [LinearOrder I] [LinearOrder M] [Nonempty I] [Nonempty M]
    [Fact (Adm I)] [Fact (Adm M)] (hI : #I = μ) (hM : #M = ν) (e : I ↪o M)
    (arr : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hν (N.pres hν M hM)))
    (hspec : ∀ v x, arr.onVertex v (N.e hμ I hI v x) =
      N.e hν M hM v ((W.template.onOrder e).onVertex v x))
    (t : SupportTerm (SigLab fs) (sigArity fs) I) :
    N.occ hν M hM (SupportTerm.along e t) = arr.mapOcc (N.occ hμ I hI t) := by
  change (⟨t.label.1, N.e hν M hM t.label.1
      (fs.realize t.label.1 (sigTerm (SupportTerm.along e t)))⟩ :
        Occurrence K S (W.asSystem hν (N.pres hν M hM))) =
    ⟨t.label.1, arr.onVertex t.label.1
      (N.e hμ I hI t.label.1 (fs.realize t.label.1 (sigTerm t)))⟩
  rw [hspec, fs.realize_map e t.label.1 (sigTerm t)]
  rfl

/-- Natural diagrams depend only on the occurrences named in an admissible base of eligible
size: entries pushed from the base may be replaced by other terms naming the same occurrence. -/
theorem General.NaturalPresentation.natDiag_congr_occ (N : NaturalPresentation W fs Adm)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) {I : Type u} [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) {L : Type u} [LinearOrder L] (f : I ↪o L) {γ : Type u}
    (t t' : γ → SupportTerm (SigLab fs) (sigArity fs) L)
    (h : ∀ c, t c = t' c ∨ ∃ s s' : SupportTerm (SigLab fs) (sigArity fs) I,
      t c = SupportTerm.along f s ∧ t' c = SupportTerm.along f s' ∧
        N.occ hμ I hI s = N.occ hμ I hI s') :
    N.NatDiag t t' := by
  intro κ κ' hκ hκ' M M' _ _ _ _ _ _ hM hM' h1 h2 e e'
  have heq : (fun a => N.occ hκ M hM (SupportTerm.along e (t a))) =
      fun a => N.occ hκ M hM (SupportTerm.along e (t' a)) := by
    funext c
    rcases h c with hc | ⟨s, s', hs, hs', ho⟩
    · rw [hc]
    · obtain ⟨arr, -, hspec⟩ := N.arrow hμ hκ I M (f.trans e) hI hM
      rw [hs, hs', SupportTerm.along_trans, SupportTerm.along_trans,
        N.occ_along hμ hκ I M hI hM (f.trans e) arr hspec s,
        N.occ_along hμ hκ I M hI hM (f.trans e) arr hspec s', ho]
  rw [heq]
  exact N.natDiag_transfer t' hκ hκ' M M' hM hM' h1 h2 e e'

/-- The designated parts for a set of vertices: all labels at those vertices, in one colour. -/
def designatedParts (fs : W.template.FiniteSupport) (𝒱 : Set S.Vertex) :
    Set (Set (SigLab fs) × Set (Fin 1)) :=
  {(({l | l.1 ∈ 𝒱} : Set (SigLab fs)), (Set.univ : Set (Fin 1)))}

/-- Condition (C) for a mixed bounded list of previous entries and parameters. -/
theorem DesignatedC.general {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {J Kf : W.Object μ hμ}
    {P : Type u} {pJ : P → Occurrence K S (W.asSystem hμ J)}
    {pK : P → Occurrence K S (W.asSystem hμ Kf)} {α : Type u}
    {d : α → Occurrence K S (W.asSystem hμ J)} {d' : α → Occurrence K S (W.asSystem hμ Kf)}
    (hC : DesignatedC W J Kf pJ pK d d') (hμinf : ℵ₀ ≤ μ) (hα : #α < μ)
    {β : Type u} (p : β → α ⊕ P) (hβ : #β < μ) :
    W.DiagramEq (X := J) (Y := Kf) (fun b => Sum.elim d pJ (p b))
      (fun b => Sum.elim d' pK (p b)) := by
  classical
  let β₁ := {q : β × P // p q.1 = Sum.inr q.2}
  have hβ₁ : #β₁ < μ := by
    refine (Cardinal.mk_le_of_injective (f := fun q : β₁ => q.val.1) ?_).trans_lt hβ
    rintro ⟨⟨b, x⟩, hx⟩ ⟨⟨b', x'⟩, hx'⟩ hbb
    dsimp only at hbb hx hx'
    subst hbb
    have : x = x' := Sum.inr_injective (hx.symm.trans hx')
    subst this
    rfl
  have hsum : #(α ⊕ β₁) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf hα hβ₁
  have h := hC (fun q : β₁ => q.val.2) hβ₁
  let φ : β → α ⊕ β₁ := fun b =>
    match hb : p b with
    | Sum.inl a => Sum.inl a
    | Sum.inr x => Sum.inr ⟨(b, x), hb⟩
  have h' := diagEq_comp_map φ _ _ hsum hβ h
  have e1 : (fun b => Sum.elim d (fun q : β₁ => pJ q.val.2) (φ b)) =
      fun b => Sum.elim d pJ (p b) := by
    funext b
    dsimp only [φ]
    split
    · next a hb => exact (congrArg (Sum.elim d pJ) hb).symm
    · next x hb => exact (congrArg (Sum.elim d pJ) hb).symm
  have e2 : (fun b => Sum.elim d' (fun q : β₁ => pK q.val.2) (φ b)) =
      fun b => Sum.elim d' pK (p b) := by
    funext b
    dsimp only [φ]
    split
    · next a hb => exact (congrArg (Sum.elim d' pK) hb).symm
    · next x hb => exact (congrArg (Sum.elim d' pK) hb).symm
  rw [e1, e2] at h'
  exact h'

private theorem designated_comparison_of_bounded_tests
    (N : NaturalPresentation W fs (fun J _ => IsPadded J)) (𝒱 : Set S.Vertex)
    {g : Cardinal.{u} → Cardinal.{u}} (hT : N.natRel.DesignatedTester (designatedParts fs 𝒱) g)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {I J' : Type u} [LinearOrder I] [LinearOrder J'] [Nonempty I] [Nonempty J'] [WellFoundedLT I]
    [Fact (IsPadded I)] [Fact (IsPadded J')] (hI : #I = μ) (hJ' : #J' = μ)
    {J : W.Object μ hμ}
    (θJ : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ (N.pres hμ I hI)))
    (hθJ : W.IsStructIso J (N.pres hμ I hI) θJ)
    (hJd : ∀ {δ : Type u} (xs : δ → Occurrence K S (W.asSystem hμ J)), #δ < μ →
      W.DiagramEq (X := J) (Y := N.pres hμ I hI) xs (fun i => θJ.mapOcc (xs i)))
    (repP : Occurrence K S (W.asSystem hμ (N.pres hμ I hI)) →
      SupportTerm (SigLab fs) (sigArity fs) I)
    (hrepP : ∀ o, N.occ hμ I hI (repP o) = o)
    {P δ : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pT : P → Occurrence K S (W.asSystem hμ (N.pres hμ J' hJ')))
    (w : δ → Occurrence K S (W.asSystem hμ J))
    (w' : δ → Occurrence K S (W.asSystem hμ (N.pres hμ J' hJ')))
    (hdes : ∀ p, (pJ p).1 ∈ 𝒱)
    (hcov : ∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o)
    {σ χ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hδσ : #δ ≤ σ) (hδμ : #δ < μ) (hgχ : g σ ≤ χ)
    (hlabχ : #(SigLab fs) ≤ χ) (hχμ : χ < μ)
    (hsum : ∀ {a b : Type u}, #a < μ → #b < μ → #(a ⊕ b) < μ)
    (key : ∀ κ, κ < μ → ∃ χ, κ ≤ χ ∧ σ < χ ∧ χ < μ ∧ χ ^ σ = χ)
    (hCχ' : ∀ {β : Type u} (u : β → P), #β ≤ χ →
      W.DiagramEq (X := J) (Y := N.pres hμ J' hJ') (Sum.elim w (fun i => pJ (u i)))
        (Sum.elim w' (fun i => pT (u i))))
    (hjoint : ∀ {β : Type u} (p : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := N.pres hμ J' hJ') (fun i => pJ (p i)) (fun i => pT (p i))) :
    DesignatedC W J (N.pres hμ J' hJ') pJ pT w w' := by
  classical
  choose repQ hrepQ using N.exists_termRep hμ J' hJ'
  let Jp := N.pres hμ I hI
  let K' := N.pres hμ J' hJ'
  let repJ : Occurrence K S (W.asSystem hμ J) → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun o => repP (θJ.mapOcc o)
  let refl : I ↪o I := (OrderIso.refl I).toOrderEmbedding
  let reflJ' : J' ↪o J' := (OrderIso.refl J').toOrderEmbedding
  let rep₂ : P → SupportTerm (SigLab fs) (sigArity fs) I := fun p => repJ (pJ p)
  let Ps : Placement (SigLab fs) (sigArity fs) I δ :=
    { J := I, f := refl, z := fun a => repJ (w a) }
  let κ : I → Fin 1 := fun _ => 0
  have hκ : Monotone κ := fun _ _ _ => le_rfl
  have hdesig : ∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 →
      Designated (designatedParts fs 𝒱) κ (repJ o) := by
    intro o ho
    have hl : (repJ o).label.1 = o.1 := congrArg Sigma.fst (hrepP (θJ.mapOcc o))
    exact ⟨_, Set.mem_singleton _, by change (repJ o).label.1 ∈ 𝒱; rw [hl]; exact ho,
      fun _ => Set.mem_univ _⟩
  intro β u hβ
  obtain ⟨χ', hκχ', hσχ', hχ'μ, hpow'⟩ := key (max χ #β) (max_lt hχμ hβ)
  have hχχ' : χ ≤ χ' := (le_max_left _ _).trans hκχ'
  have hβχ' : #β ≤ χ' := (le_max_right _ _).trans hκχ'
  let q₂ : ∀ {β : Type u}, #β ≤ χ' → (β → P) →
      δ ⊕ β → SupportTerm (SigLab fs) (sigArity fs) J' :=
    fun _ p => Sum.elim (fun a => repQ (w' a)) (fun b => repQ (pT (p b)))
  have hlen₂ : ∀ {β : Type u}, #β ≤ χ' → #(δ ⊕ β) < μ :=
    fun hβ => hsum hδμ (hβ.trans_lt hχ'μ)
  have hcoh₂ : ∀ {β β' : Type u} (hβ : #β ≤ χ') (hβ' : #β' ≤ χ') (p : β → P) (ι : β' → β),
      N.placementRel.R (fun i => q₂ hβ p (Sum.map id ι i)) (q₂ hβ' (fun b => p (ι b))) := by
    intro β β' hβ hβ' p ι
    have e : (fun i => q₂ hβ p (Sum.map id ι i)) = q₂ hβ' (fun b => p (ι b)) := by
      funext i; rcases i with a | b <;> rfl
    rw [e]
    change N.NatDiag _ _
    exact N.natDiag_refl _
  -- the diagram of a source-side list against a target-side list, as a natural diagram
  have hnat : ∀ {δ : Type u} (hδ : #δ < μ) (xs : δ → Occurrence K S (W.asSystem hμ J))
      (ys : δ → Occurrence K S (W.asSystem hμ K')),
      W.DiagramEq (X := J) (Y := K') xs ys →
      N.NatDiag (fun i => repJ (xs i)) (fun i => repQ (ys i)) := by
    intro δ hδ xs ys h
    refine N.natDiag_of_diagramEq _ _ hμ hμ I J' hI hJ' hδ hδ refl reflJ' ?_
    have e1 : (fun i => N.occ hμ I hI (SupportTerm.along refl (repJ (xs i)))) =
        fun i => θJ.mapOcc (xs i) := by
      funext i; rw [SupportTerm.along_refl]; exact hrepP _
    have e2 : (fun i => N.occ hμ J' hJ' (SupportTerm.along reflJ' (repQ (ys i)))) = ys := by
      funext i; rw [SupportTerm.along_refl]; exact hrepQ _
    rw [e1, e2]
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hJd _ hδ)) h
  have hnat' : ∀ {δ : Type u} (hδ : #δ < μ) (xs : δ → Occurrence K S (W.asSystem hμ J))
      (ys : δ → Occurrence K S (W.asSystem hμ K')),
      N.NatDiag (fun i => repJ (xs i)) (fun i => repQ (ys i)) →
      W.DiagramEq (X := J) (Y := K') xs ys := by
    intro δ hδ xs ys h
    have H := h hμ hμ I J' hI hJ' hδ hδ refl reflJ'
    have e1 : (fun i => N.occ hμ I hI (SupportTerm.along refl (repJ (xs i)))) =
        fun i => θJ.mapOcc (xs i) := by
      funext i; rw [SupportTerm.along_refl]; exact hrepP _
    have e2 : (fun i => N.occ hμ J' hJ' (SupportTerm.along reflJ' (repQ (ys i)))) = ys := by
      funext i; rw [SupportTerm.along_refl]; exact hrepQ _
    rw [e1, e2] at H
    exact W.diagram_trans _ _ _ _ _ _ (hJd _ hδ) H
  have hPs : ∀ {β : Type u} (p : β → P),
      Ps.joint (fun b => rep₂ (p b)) =
        fun i => repJ (Sum.elim w (fun b => pJ (p b)) i) := by
    intro β p
    funext i
    rcases i with a | b
    · rfl
    · change SupportTerm.along refl (rep₂ (p b)) = _
      rw [SupportTerm.along_refl]
      rfl
  have hq₂ : ∀ {β : Type u} (hβ : #β ≤ χ') (p : β → P),
      q₂ hβ p = fun i => repQ (Sum.elim w' (fun b => pT (p b)) i) := by
    intro β hβ p
    funext i
    rcases i with a | b <;> rfl
  have hloc₂ : ∀ {β : Type u} (hβ : #β ≤ χ') (p : β → P),
      ∃ Pl : Placement (SigLab fs) (sigArity fs) I δ,
        N.placementRel.R (Pl.joint (fun b => rep₂ (p b))) (q₂ hβ p) := by
    intro β hβ p
    have hβμ : #β < μ := hβ.trans_lt hχ'μ
    obtain ⟨ψ, hψ, hψv⟩ := (W.diagram_iso K' J _ _ hβμ).1
      (W.diagram_symm _ _ _ _ (hjoint p hβμ))
    let z0 : δ → Occurrence K S (W.asSystem hμ J) := fun a => ψ.mapOcc (w' a)
    have hz : W.DiagramEq (X := K') (Y := J) (Sum.elim w' (fun b => pT (p b)))
        (Sum.elim z0 (fun b => pJ (p b))) :=
      (W.diagram_iso K' J _ _ (hlen₂ hβ)).2 ⟨ψ, hψ, fun i => by
        rcases i with a | b
        · rfl
        · exact hψv b⟩
    refine ⟨{ J := I, f := refl, z := fun a => repJ (z0 a) }, ?_⟩
    change N.NatDiag _ _
    have e : Placement.joint ({ J := I, f := refl, z := fun a => repJ (z0 a) } :
          Placement (SigLab fs) (sigArity fs) I δ) (fun b => rep₂ (p b)) =
        fun i => repJ (Sum.elim z0 (fun b => pJ (p b)) i) := by
      funext i
      rcases i with a | b
      · rfl
      · change SupportTerm.along refl (rep₂ (p b)) = _
        rw [SupportTerm.along_refl]
        rfl
    rw [e, hq₂ hβ p]
    exact @hnat _ (hlen₂ hβ) _ _ (W.diagram_symm _ _ _ _ hz)
  obtain ⟨P', hP'⟩ := N.placementRel.compact_placement rep₂ σ χ' hσ hδσ hσχ'
    (hlabχ.trans hχχ') hpow' q₂ hcoh₂ hloc₂
  have hsmall : ∀ Y : Set (SupportTerm (SigLab fs) (sigArity fs) I),
      (∀ t ∈ Y, Designated (designatedParts fs 𝒱) κ t) → #Y ≤ g σ →
      N.natRel.AgreeOnTerms Ps P' Y := by
    intro Y hY hYcard β₀ par hpar
    have hex : ∀ t : ↥Y, ∃ p : P, N.occ hμ I hI (rep₂ p) = N.occ hμ I hI t.val := by
      intro t
      obtain ⟨Q, hQ, hl, -⟩ := hY t.val t.property
      rw [Set.mem_singleton_iff.mp hQ] at hl
      have hl' : t.val.label.1 ∈ 𝒱 := hl
      obtain ⟨x, hx⟩ := (W.isStructIso_bijective J Jp θJ hθJ t.val.label.1).2
        (N.occ hμ I hI t.val).2
      obtain ⟨p, hp⟩ := hcov ⟨t.val.label.1, x⟩ hl'
      refine ⟨p, ?_⟩
      change N.occ hμ I hI (repP (θJ.mapOcc (pJ p))) = _
      rw [hrepP, hp]
      exact Sigma.ext rfl (heq_of_eq hx)
    choose pY hpY using hex
    have hYχ : #(↥Y) ≤ χ := hYcard.trans hgχ
    have hYχ' : #(↥Y) ≤ χ' := hYχ.trans hχχ'
    have h1 : N.NatDiag (P'.joint (fun t => rep₂ (pY t))) (q₂ hYχ' pY) := hP' hYχ' pY
    have h2 : N.NatDiag (Ps.joint (fun t => rep₂ (pY t))) (q₂ hYχ' pY) := by
      rw [hPs pY, hq₂ hYχ' pY]
      exact @hnat _ (hlen₂ hYχ') _ _ (hCχ' pY hYχ)
    have c1 : N.NatDiag (Ps.joint (Subtype.val : ↥Y → _)) (Ps.joint (fun t => rep₂ (pY t))) := by
      refine N.natDiag_congr_occ hμ hI Ps.f _ _ fun i => ?_
      rcases i with a | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t.val, rep₂ (pY t), rfl, rfl, (hpY t).symm⟩
    have c2 : N.NatDiag (P'.joint (fun t => rep₂ (pY t))) (P'.joint (Subtype.val : ↥Y → _)) := by
      refine N.natDiag_congr_occ hμ hI P'.f _ _ fun i => ?_
      rcases i with a | t
      · exact Or.inl rfl
      · exact Or.inr ⟨rep₂ (pY t), t.val, rfl, rfl, hpY t⟩
    have base : N.NatDiag (Ps.joint (Subtype.val : ↥Y → _)) (P'.joint (Subtype.val : ↥Y → _)) :=
      N.natDiag_trans _ _ _ c1 (N.natDiag_trans _ _ _ h2
        (N.natDiag_trans _ _ _ (N.natDiag_symm _ _ h1) c2))
    have hIndexed : N.NatDiag
        (fun i => Ps.joint (Subtype.val : ↥Y → _)
          (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)) i))
        (fun i => P'.joint (Subtype.val : ↥Y → _)
          (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)) i)) :=
      N.natDiag_reindex _ _ (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y))) base
    have hleft : (fun i => Ps.joint (Subtype.val : ↥Y → _)
        (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)) i)) = Ps.joint par := by
      funext i; cases i <;> rfl
    have hright : (fun i => P'.joint (Subtype.val : ↥Y → _)
        (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)) i)) = P'.joint par := by
      funext i; cases i <;> rfl
    rw [hleft, hright] at hIndexed
    exact @hIndexed
  have hag := hT κ hκ σ hσ hδσ Ps P' hsmall
  have h3 : N.NatDiag (Ps.joint (fun b => rep₂ (u b))) (P'.joint (fun b => rep₂ (u b))) :=
    hag (fun b => rep₂ (u b)) (fun b => hdesig _ (hdes (u b)))
  have h4 : N.NatDiag (P'.joint (fun b => rep₂ (u b))) (q₂ hβχ' u) := hP' hβχ' u
  have h5 : N.NatDiag (Ps.joint (fun b => rep₂ (u b))) (q₂ hβχ' u) :=
    N.natDiag_trans _ _ _ h3 h4
  rw [hPs u, hq₂ hβχ' u] at h5
  exact @hnat' _ (hlen₂ hβχ') _ _ h5

/-- **The extension step at one closed level**, for a natural presentation with a designated
tester `g`: compact placement in a well-ordered chart of the target, then uniform testing over
the designated sorts of a well-ordered chart of the source. -/
theorem designated_step_core (N : NaturalPresentation W fs (fun J _ => IsPadded J))
    (𝒱 : Set S.Vertex) {g : Cardinal.{u} → Cardinal.{u}}
    (hT : N.natRel.DesignatedTester (designatedParts fs 𝒱) g)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hμ0 : ℵ₀ < μ) (hlab : #(SigLab fs) < μ)
    (hg : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    (hpowc : ∀ κ, ℵ₀ ≤ κ → κ < μ → (2 : Cardinal.{u}) ^ κ < μ) :
    DesignatedStepAt W 𝒱 hμ := by
  intro J Kf P pJ pK hdes hcov α γ d d' c hα hγ hC
  classical
  have hμinf : ℵ₀ ≤ μ := hμ0.le
  have hsum : ∀ {a b : Type u}, #a < μ → #b < μ → #(a ⊕ b) < μ := by
    intro a b ha hb
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ha hb
  -- one well-ordered chart for both objects
  let I := lvlOrder μ
  have hI : #I = μ := mk_lvlOrder hμinf
  have : Fact (IsPadded I) := ⟨ret_padded _⟩
  let Jp := N.pres hμ I hI
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  obtain ⟨θJ, hθJ, -⟩ := (W.diagram_iso J Jp _ _ h0).1 (W.diagram_empty J Jp)
  obtain ⟨θK, hθK, -⟩ := (W.diagram_iso Kf Jp _ _ h0).1 (W.diagram_empty Kf Jp)
  have hJd : ∀ {δ : Type u} (xs : δ → Occurrence K S (W.asSystem hμ J)), #δ < μ →
      W.DiagramEq (X := J) (Y := Jp) xs (fun i => θJ.mapOcc (xs i)) := fun xs h =>
    (W.diagram_iso _ _ _ _ h).2 ⟨θJ, hθJ, fun _ => rfl⟩
  have hKd : ∀ {δ : Type u} (xs : δ → Occurrence K S (W.asSystem hμ Kf)), #δ < μ →
      W.DiagramEq (X := Kf) (Y := Jp) xs (fun i => θK.mapOcc (xs i)) := fun xs h =>
    (W.diagram_iso _ _ _ _ h).2 ⟨θK, hθK, fun _ => rfl⟩
  choose repP hrepP using N.exists_termRep hμ I hI
  let repJ : Occurrence K S (W.asSystem hμ J) → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun o => repP (θJ.mapOcc o)
  let repK : Occurrence K S (W.asSystem hμ Kf) → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun o => repP (θK.mapOcc o)
  let refl : I ↪o I := (OrderIso.refl I).toOrderEmbedding
  -- cardinals
  let σ : Cardinal.{u} := max (#α + #γ) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσμ : σ < μ := max_lt (add_lt_of_lt hμinf hα hγ) hμ0
  have hγσ : #γ ≤ σ := le_add_self.trans (le_max_left _ _)
  have hαγσ : #(α ⊕ γ) ≤ σ := by
    rw [mk_sum, lift_id, lift_id]; exact le_max_left _ _
  have key : ∀ κ, κ < μ → ∃ χ, κ ≤ χ ∧ σ < χ ∧ χ < μ ∧ χ ^ σ = χ := by
    intro κ hκ
    let lam := max κ σ
    have hlam : lam < μ := max_lt hκ hσμ
    have hlamσ : σ ≤ lam := le_max_right _ _
    refine ⟨2 ^ lam, (le_max_left _ _).trans (cantor _).le, hlamσ.trans_lt (cantor _),
      hpowc _ (hσ.trans hlamσ) hlam, ?_⟩
    rw [← power_mul, mul_eq_left (hσ.trans hlamσ) hlamσ (aleph0_pos.trans_le hσ).ne']
  obtain ⟨χ, hκχ, hσχ, hχμ, hpow⟩ := key (max (max (g σ) #(SigLab fs)) #α)
    (max_lt (max_lt (hg σ hσ hσμ) hlab) hα)
  have hgχ : g σ ≤ χ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκχ
  have hlabχ : #(SigLab fs) ≤ χ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκχ
  have hαχ : #α ≤ χ := (le_max_right _ _).trans hκχ
  have hχinf : ℵ₀ ≤ χ := hσ.trans hσχ.le
  -- Step 1: compact placement in the chart of the target
  let A := α ⊕ P
  let srcA : A → Occurrence K S (W.asSystem hμ J) := Sum.elim d pJ
  let tgtA : A → Occurrence K S (W.asSystem hμ Kf) := Sum.elim d' pK
  let rep : A → SupportTerm (SigLab fs) (sigArity fs) I := fun x => repK (tgtA x)
  let q : ∀ {β : Type u}, #β ≤ χ → (β → A) → γ ⊕ β → SupportTerm (SigLab fs) (sigArity fs) I :=
    fun _ p => Sum.elim (fun a => repJ (c a)) (fun b => repJ (srcA (p b)))
  have hlen : ∀ {β : Type u}, #β ≤ χ → #(γ ⊕ β) < μ := fun hβ => hsum hγ (hβ.trans_lt hχμ)
  have hcoh : ∀ {β β' : Type u} (hβ : #β ≤ χ) (hβ' : #β' ≤ χ) (p : β → A) (ι : β' → β),
      N.placementRel.R (fun i => q hβ p (Sum.map id ι i)) (q hβ' (fun b => p (ι b))) := by
    intro β β' hβ hβ' p ι
    have e : (fun i => q hβ p (Sum.map id ι i)) = q hβ' (fun b => p (ι b)) := by
      funext i; rcases i with a | b <;> rfl
    rw [e]
    change N.NatDiag _ _
    exact N.natDiag_refl _
  have hloc : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      ∃ Pl : Placement (SigLab fs) (sigArity fs) I γ,
        N.placementRel.R (Pl.joint (fun b => rep (p b))) (q hβ p) := by
    intro β hβ p
    have hβμ : #β < μ := hβ.trans_lt hχμ
    obtain ⟨ψ, hψ, hψv⟩ := (W.diagram_iso J Kf _ _ hβμ).1 (hC.general hμinf hα p hβμ)
    let z0 : γ → Occurrence K S (W.asSystem hμ Kf) := fun a => ψ.mapOcc (c a)
    have hz : W.DiagramEq (X := J) (Y := Kf) (Sum.elim c (fun b => srcA (p b)))
        (Sum.elim z0 (fun b => tgtA (p b))) :=
      (W.diagram_iso J Kf _ _ (hlen hβ)).2 ⟨ψ, hψ, fun i => by
        rcases i with a | b
        · rfl
        · exact hψv b⟩
    refine ⟨{ J := I, f := refl, z := fun a => repK (z0 a) }, ?_⟩
    change N.NatDiag _ _
    refine N.natDiag_of_diagramEq _ _ hμ hμ I I hI hI (hlen hβ) (hlen hβ) refl refl ?_
    have hj : (fun i => N.occ hμ I hI (SupportTerm.along refl
        (Placement.joint { J := I, f := refl, z := fun a => repK (z0 a) }
          (fun b => rep (p b)) i))) =
        fun i => θK.mapOcc (Sum.elim z0 (fun b => tgtA (p b)) i) := by
      funext i
      rcases i with a | b
      · change N.occ hμ I hI (SupportTerm.along refl (repK (z0 a))) = _
        rw [SupportTerm.along_refl]; exact hrepP _
      · change N.occ hμ I hI (SupportTerm.along refl (SupportTerm.along refl (rep (p b)))) = _
        rw [SupportTerm.along_refl, SupportTerm.along_refl]; exact hrepP _
    have hq : (fun i => N.occ hμ I hI (SupportTerm.along refl (q hβ p i))) =
        fun i => θJ.mapOcc (Sum.elim c (fun b => srcA (p b)) i) := by
      funext i
      rcases i with a | b
      · change N.occ hμ I hI (SupportTerm.along refl (repJ (c a))) = _
        rw [SupportTerm.along_refl]; exact hrepP _
      · change N.occ hμ I hI (SupportTerm.along refl (repJ (srcA (p b)))) = _
        rw [SupportTerm.along_refl]; exact hrepP _
    rw [hj, hq]
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hKd _ (hlen hβ)))
      (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hz) (hJd _ (hlen hβ)))
  obtain ⟨Pl, hP⟩ := N.placementRel.compact_placement rep σ χ hσ hγσ hσχ hlabχ hpow q hcoh hloc
  obtain ⟨J', _, _, _, hJ', slot, incl, z', hslot, hz'⟩ := N.exists_adm_hull hI hμ0 Pl.f hγ Pl.z
  let K' := N.pres hμ J' hJ'
  obtain ⟨kp, hkp, hkspec⟩ := N.arrow hμ hμ I J' slot hI hJ'
  let k := θK.comp kp
  have hk : W.permitted (X := Kf) (Y := K') k :=
    W.comp θK kp (W.structural_iso _ _ θK hθK) hkp
  let c' : γ → Occurrence K S (W.asSystem hμ K') := fun a => N.occ hμ J' hJ' (z' a)
  have hocc : ∀ t, N.occ hμ J' hJ' (SupportTerm.along slot t) = kp.mapOcc (N.occ hμ I hI t) :=
    fun t => N.occ_along hμ hμ I J' hI hJ' slot kp hkspec t
  have hCχ : ∀ {β : Type u} (hβ : #β ≤ χ) (p : β → A),
      W.DiagramEq (X := J) (Y := K') (Sum.elim c (fun b => srcA (p b)))
        (Sum.elim c' (fun b => k.mapOcc (tgtA (p b)))) := by
    intro β hβ p
    have hPβ : N.NatDiag (Pl.joint (fun b => rep (p b))) (q hβ p) := hP hβ p
    let jt : γ ⊕ β → SupportTerm (SigLab fs) (sigArity fs) J' :=
      Sum.elim z' (fun b => SupportTerm.along slot (rep (p b)))
    have hjt : Pl.joint (fun b => rep (p b)) = fun i => SupportTerm.along incl (jt i) := by
      funext i
      rcases i with a | b
      · exact (hz' a).symm
      · exact SupportTerm.ext_of_label_eq rfl fun k => (hslot _).symm
    have hq' : q hβ p = fun i => SupportTerm.along refl (q hβ p i) := by
      funext i; exact (SupportTerm.along_refl _).symm
    rw [hjt, hq'] at hPβ
    have H := N.natDiag_of_along jt (q hβ p) incl refl hPβ hμ hμ J' I hJ' hI (hlen hβ) (hlen hβ)
      (OrderIso.refl J').toOrderEmbedding refl
    simp only [refl, SupportTerm.along_refl] at H
    have h1 : (fun i => N.occ hμ J' hJ' (jt i)) =
        Sum.elim c' (fun b => k.mapOcc (tgtA (p b))) := by
      funext i
      rcases i with a | b
      · rfl
      · change N.occ hμ J' hJ' (SupportTerm.along slot (repK (tgtA (p b)))) = _
        rw [hocc, hrepP]; rfl
    have h2 : (fun i => N.occ hμ I hI (q hβ p i)) =
        fun i => θJ.mapOcc (Sum.elim c (fun b => srcA (p b)) i) := by
      funext i
      rcases i with a | b
      · exact hrepP _
      · exact hrepP _
    rw [h1, h2] at H
    exact W.diagram_trans _ _ _ _ _ _ (hJd _ (hlen hβ)) (W.diagram_symm _ _ _ _ H)
  refine ⟨K', k, c', hk, ?_⟩
  -- Step 2: uniform testing over the designated sorts of the source chart
  let w : α ⊕ γ → Occurrence K S (W.asSystem hμ J) := Sum.elim d c
  let w' : α ⊕ γ → Occurrence K S (W.asSystem hμ K') := Sum.elim (fun i => k.mapOcc (d' i)) c'
  have hαγ : #(α ⊕ γ) < μ := hsum hα hγ
  have hCχ' : ∀ {β : Type u} (u : β → P), #β ≤ χ →
      W.DiagramEq (X := J) (Y := K') (Sum.elim w (fun i => pJ (u i)))
        (Sum.elim w' (fun i => k.mapOcc (pK (u i)))) := by
    intro β u hβ
    have hαβ : #(α ⊕ β) ≤ χ := by
      rw [mk_sum, lift_id, lift_id]; exact add_le_of_le hχinf hαχ hβ
    let p : α ⊕ β → A := Sum.elim (fun a => Sum.inl a) (fun b => Sum.inr (u b))
    have H := hCχ hαβ p
    let φ : (α ⊕ γ) ⊕ β → γ ⊕ (α ⊕ β) := fun i =>
      match i with
      | Sum.inl (Sum.inl a) => Sum.inr (Sum.inl a)
      | Sum.inl (Sum.inr x) => Sum.inl x
      | Sum.inr b => Sum.inr (Sum.inr b)
    have H' := diagEq_comp_map φ _ _ (hlen hαβ) (hsum hαγ (hβ.trans_lt hχμ)) H
    have e1 : (fun i => Sum.elim c (fun b => srcA (p b)) (φ i)) =
        Sum.elim w (fun i => pJ (u i)) := by
      funext i; rcases i with (a | x) | b <;> rfl
    have e2 : (fun i => Sum.elim c' (fun b => k.mapOcc (tgtA (p b))) (φ i)) =
        Sum.elim w' (fun i => k.mapOcc (pK (u i))) := by
      funext i; rcases i with (a | x) | b <;> rfl
    rw [e1, e2] at H'
    exact H'
  have hjoint : ∀ {β : Type u} (p : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := K') (fun i => pJ (p i)) (fun i => k.mapOcc (pK (p i))) := by
    intro β p hβ
    have h2 := (W.diagram_restrict J Kf d d' (fun i => pJ (p i)) (fun i => pK (p i))
      (hC p hβ)).2
    exact W.diagram_trans _ _ _ _ _ _ h2 (W.diagram_preserved Kf K' k hk _ hβ hβ)
  intro β u hu
  exact designated_comparison_of_bounded_tests N 𝒱 hT hμ hI hJ' θJ hθJ hJd repP hrepP
    pJ (fun p => k.mapOcc (pK p)) w w' hdes hcov hσ hαγσ hαγ hgχ hlabχ hχμ
    (fun ha hb => hsum ha hb) key (fun u hu => hCχ' u hu) (fun p hp => hjoint p hp) u hu

/-- **The extension step for condition (C)** holds at sufficiently closed levels: compact
placement in a well-ordered chart of the target, then uniform testing over the designated
term sorts of a well-ordered chart of the source (`designated_step_core`). The levels are
those closed under the designated testing bound and exponentiation, above the label set. -/
theorem designated_step {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (hE : EligibleSubclass W.eligible W.eligible) (𝒱 : Set S.Vertex) :
    ∃ T, EligibleSubclass W.eligible T ∧
      ∀ μ (hμ : μ ∈ W.eligible), μ ∈ T → DesignatedStepAt W 𝒱 hμ := by
  classical
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨g, -, -, hT⟩ := N.natRel.exists_designatedTester (designatedParts fs 𝒱)
  let G : Cardinal.{u} → Cardinal.{u} := fun σ => max (g σ) (2 ^ σ)
  let P := singleModelDataOfCategorical K
  let C : General.LevelClosure W W.eligible := ⟨P, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem P W.eligible hE.2.1 hE.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem P W.eligible hE.2.1 hE.2.2 κ).2⟩⟩
  let Sclosed := testingClosed C G
  have hS : EligibleSubclass W.eligible Sclosed := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hE.2.2 G⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P W.eligible hE.2.1 hE.2.2 G κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨eligibleTail Sclosed (Order.succ #(SigLab fs)), hS.tail _, ?_⟩
  intro μ hμ hμT
  have hcl := hμT.1.2.2
  exact designated_step_core N 𝒱 hT hμ hμT.1.2.1 ((Order.lt_succ _).trans_le hμT.2)
    (fun σ hσ hσμ => (le_max_left _ _).trans_lt (hcl σ hσ hσμ))
    (fun κ hκ hκμ => (le_max_right _ _).trans_lt (hcl κ hκ hκμ))

end
end AEC
