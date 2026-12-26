/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralDesignatedTesting

/-!
# Lemma 6.5 on designated parts

Lemma 8.4's proof applies Proposition 6.3 to a layout "with designated term parts"
(aec.tex 3373). `AEC/Section7/GeneralDesignatedTesting.lean` proves Proposition 6.3 for designated
parts; this file derives the testing sentence of Lemma 6.5 from it, exactly as
`general_65_testing_wellOrdered` derives the usual one from Proposition 6.3.
-/

@[expose] public section

namespace AEC.General

noncomputable section

open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
variable {W : WorkingScheme K S} {fs : W.template.FiniteSupport} {μ : Cardinal.{u}}
  {hμ : μ ∈ W.eligible} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}

/-- **The designated testing clause of Lemma 6.5 over one base.** As `TestingClause`, but the
queries are lists of *designated terms* of the presentation (a term of the colour/label parts `𝒜`
of the monotone colouring `κ` of the base), read in the system by `N.occ`: two bounded actual tuples
have equal diagrams over every designated list of size `< μ` if and only if they do over every
designated list of size at most `g σ`. -/
def DesignatedTestingClause {m : ℕ} (𝒜 : Set (Set (SigLab fs) × Set (Fin m)))
    (N : NaturalPresentation W fs Adm) (hμ : μ ∈ W.eligible) (g : Cardinal.{u} → Cardinal.{u})
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) (κ : I → Fin m) :
    Prop :=
  ∀ {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hμ B₁)),
    W.permitted (X := N.pres hμ I hI) (Y := B₀) f₀ →
    W.permitted (X := N.pres hμ I hI) (Y := B₁) f₁ →
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → g σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀)) (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∀ {β : Type u} (t : β → SupportTerm (SigLab fs) (sigArity fs) I),
          (∀ b, Designated 𝒜 κ (t b)) → #β < μ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (N.occ hμ I hI (t i))) d₀)
            (Sum.elim (fun i => occMap f₁ (N.occ hμ I hI (t i))) d₁)) ↔
        (∀ {β : Type u} (t : β → SupportTerm (SigLab fs) (sigArity fs) I),
          (∀ b, Designated 𝒜 κ (t b)) → #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (N.occ hμ I hI (t i))) d₀)
            (Sum.elim (fun i => occMap f₁ (N.occ hμ I hI (t i))) d₁))

/-- **Lemma 6.5's testing sentence on designated parts, over a well-ordered base.** Proof of
`general_65_testing_wellOrdered`, with Proposition 6.3 replaced by its designated-part form
(`NatRel.exists_designatedTester`): the queries are designated term lists, so no representation
of an occurrence by a term is chosen. -/
theorem general_65_testing_wellOrdered_designated (hW : IsWorkingPackageCore W)
    {T5 : Set Cardinal.{u}} (C : LevelClosure W T5) (N : NaturalPresentation W fs Adm)
    {m : ℕ} (𝒜 : Set (Set (SigLab fs) × Set (Fin m))) {g : Cardinal.{u} → Cardinal.{u}}
    (hg : N.natRel.DesignatedTester 𝒜 g) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
    [WellFoundedLT I] (hI : #I = μ) (κ : I → Fin m) (hκ : Monotone κ) :
    DesignatedTestingClause 𝒜 N hμ (fun σ => g σ ⊔ σ ⊔ labelSup fs) hI κ := by
  classical
  intro B₀ B₁ f₀ f₁ hf₀ hf₁ σ hσ hgσ α hα d₀ d₁
  refine ⟨fun h β t ht hb => h t ht (hb.trans_lt hgσ), fun h => ?_⟩
  intro β t ht hβ
  set Gσ : Cardinal.{u} := g σ ⊔ σ ⊔ labelSup fs with hGσ
  have hσG : σ ≤ Gσ := le_sup_right.trans le_sup_left
  have hgG : g σ ≤ Gσ := le_sup_left.trans le_sup_left
  have hLG : labelSup fs ≤ Gσ := le_sup_right
  have := S.vertexFinite
  have hlabv : ∀ v, #(fs.Lab v) ≤ labelSup fs := fun v =>
    le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v
  have hGinf : ℵ₀ ≤ Gσ := hσ.trans hσG
  have hsig : #(SigLab fs) ≤ Gσ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => Gσ) fun v => (hlabv v).trans hLG).trans ?_
    rw [sum_const']
    exact (mul_le_mul' ((mk_lt_aleph0 S.Vertex).le.trans hGinf) le_rfl).trans
      (mul_eq_self hGinf).le
  -- the test cardinal `χ = 2 ^ (|c| + g σ + σ + b)`
  have hel : μ ∈ C.P.eligible := (hμC.2.1 ℵ₀ le_rfl hμ0).1.1
  have hsl := hel.1.working.strongLimit
  let lam : Cardinal.{u} := #β + Gσ
  have hlamμ : lam < μ := add_lt_of_lt hμ0.le hβ hgσ
  have hGlam : Gσ ≤ lam := le_add_left le_rfl
  have hσlam : σ ≤ lam := hσG.trans hGlam
  have hβlam : #β ≤ lam := le_add_right le_rfl
  let χ : Cardinal.{u} := (2 : Cardinal.{u}) ^ lam
  have hχμ : χ < μ := hsl.isStrongPrelimit hlamμ
  have hlamχ : lam < χ := cantor lam
  have hpow : χ ^ σ = χ := by
    rw [← power_mul, mul_eq_left (hσ.trans hσlam) hσlam (ne_of_gt (aleph0_pos.trans_le hσ))]
  have hbχ : ∀ v, #(fs.Lab v) < χ := fun v => (((hlabv v).trans hLG).trans hGlam).trans_lt hlamχ
  have hlenG : ∀ {γ : Type u}, #γ ≤ Gσ → #(α ⊕ γ) < μ := fun {γ} hγ => by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσG) hγ).trans_lt ((add_eq_self hGinf).le.trans_lt hgσ)
  -- Lemma 6.4 for the constant prescriptions `d₀` over `f₀` and `d₁` over `f₁`
  have hcohc : ∀ {B : W.Object μ hμ}
      (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) (W.asSystem hμ B))
      (d : α → Occurrence K S (W.asSystem hμ B)) {β β' : Type u} (p : β →
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI))) (ι : β' → β),
      W.DiagramEq (X := B) (Y := B)
        (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i))
        (Sum.elim d (fun b => occMap f (p (ι b)))) := by
    intro B f d β β' p ι
    have heq : (fun i => Sum.elim d (fun b => occMap f (p b)) (Sum.map id ι i)) =
        Sum.elim d (fun b => occMap f (p (ι b))) := by
      funext i; cases i <;> rfl
    rw [heq]
    exact W.diagram_refl B _
  obtain ⟨J₀, _, _, _, hJ₀, slot₀, z₀, hz₀⟩ := general_64_wellOrdered hW C hμC hμ0 hlab N hI σ χ hσ
    (hσlam.trans_lt hlamχ) hχμ hpow hbχ hα (fun _ _ => B₀) (fun _ _ => f₀) (fun _ _ => hf₀)
    (fun _ _ => d₀) (fun {β β'} _ _ p ι => hcohc f₀ d₀ p ι)
  obtain ⟨J₁, _, _, _, hJ₁, slot₁, z₁, hz₁⟩ := general_64_wellOrdered hW C hμC hμ0 hlab N hI σ χ hσ
    (hσlam.trans_lt hlamχ) hχμ hpow hbχ hα (fun _ _ => B₁) (fun _ _ => f₁) (fun _ _ => hf₁)
    (fun _ _ => d₁) (fun {β β'} _ _ p ι => hcohc f₁ d₁ p ι)
  -- the outputs as placements over `I`
  choose rep₀ hrep₀ using N.exists_termRep hμ J₀ hJ₀
  choose rep₁ hrep₁ using N.exists_termRep hμ J₁ hJ₁
  let P₀ : Placement (SigLab fs) (sigArity fs) I α :=
    { J := J₀, f := slot₀, z := fun a => rep₀ (z₀ a) }
  let P₁ : Placement (SigLab fs) (sigArity fs) I α :=
    { J := J₁, f := slot₁, z := fun a => rep₁ (z₁ a) }
  have ev₀ : ∀ {γ : Type u} (par : γ → SupportTerm (SigLab fs) (sigArity fs) I),
      (fun c => (N.occ hμ J₀ hJ₀ (SupportTerm.along (OrderIso.refl J₀).toOrderEmbedding (P₀.joint
        par c)) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J₀ hJ₀)))) =
      Sum.elim z₀ (fun b => (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (N.occ hμ I hI (par b))) := by
    intro γ par
    funext c
    rw [SupportTerm.along_refl]
    rcases c with a | b
    · exact hrep₀ (z₀ a)
    · change N.occ hμ J₀ hJ₀ (SupportTerm.along slot₀ (par b)) =
        (N.atLevel hμ).pushOcc slot₀ hI hJ₀ (N.occ hμ I hI (par b))
      exact ((N.atLevel hμ).pushOcc_term slot₀ hI hJ₀ (par b).label.1 (sigTerm (par b))).symm
  have ev₁ : ∀ {γ : Type u} (par : γ → SupportTerm (SigLab fs) (sigArity fs) I),
      (fun c => (N.occ hμ J₁ hJ₁ (SupportTerm.along (OrderIso.refl J₁).toOrderEmbedding (P₁.joint
        par c)) :
        Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres J₁ hJ₁)))) =
      Sum.elim z₁ (fun b => (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (N.occ hμ I hI (par b))) := by
    intro γ par
    funext c
    rw [SupportTerm.along_refl]
    rcases c with a | b
    · exact hrep₁ (z₁ a)
    · change N.occ hμ J₁ hJ₁ (SupportTerm.along slot₁ (par b)) =
        (N.atLevel hμ).pushOcc slot₁ hI hJ₁ (N.occ hμ I hI (par b))
      exact ((N.atLevel hμ).pushOcc_term slot₁ hI hJ₁ (par b).label.1 (sigTerm (par b))).symm
  -- the outputs of Lemma 6.4 agree over every set of at most `g σ` designated terms
  have hagree : ∀ Y : Set (SupportTerm (SigLab fs) (sigArity fs) I),
      (∀ t ∈ Y, Designated 𝒜 κ t) → #Y ≤ g σ → N.natRel.AgreeOnTerms P₀ P₁ Y := by
    intro Y hY hYcard
    let tm : ↥Y → SupportTerm (SigLab fs) (sigArity fs) I := fun y => y.val
    have hT : #↥Y ≤ Gσ := hYcard.trans hgG
    let c' : ↥Y → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres I hI)) :=
      fun y => N.occ hμ I hI (tm y)
    have hTχ : #↥Y ≤ χ := (hT.trans hGlam).trans hlamχ.le
    have H0 := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ (hz₀ hTχ c'))
      (W.diagram_trans _ _ _ _ _ _
        ((diagEq_sumComm _ _ _ _).1 (h tm (fun y => hY y.val y.property) hT)) (hz₁ hTχ c'))
    rw [← ev₀ tm, ← ev₁ tm] at H0
    have hND : N.NatDiag (P₀.joint tm) (P₁.joint tm) :=
      N.natDiag_of_diagramEq (P₀.joint tm) (P₁.joint tm) hμ hμ J₀ J₁ hJ₀ hJ₁
      (hlenG hT) (hlenG hT) (OrderIso.refl J₀).toOrderEmbedding (OrderIso.refl
        J₁).toOrderEmbedding H0
    intro γ par hpar
    let ι : γ → ↥Y := fun b => ⟨par b, hpar b⟩
    have hι : ∀ (P : Placement (SigLab fs) (sigArity fs) I α),
        P.joint par = fun x => P.joint tm (Sum.map id ι x) := by
      intro P
      funext x
      rcases x with a | b <;> rfl
    change N.NatDiag _ _
    rw [hι P₀, hι P₁]
    exact N.natDiag_reindex _ _ (Sum.map id ι) hND
  -- the designated Proposition 6.3: they agree over all designated terms
  have hall := hg κ hκ σ hσ hα P₀ P₁ hagree
  have hND : N.NatDiag (P₀.joint t) (P₁.joint t) := hall t ht
  have hlenβ : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (hα.trans hσlam) hβlam).trans_lt
      ((add_eq_self (hσ.trans hσlam)).le.trans_lt hlamμ)
  have H := hND hμ hμ J₀ J₁ hJ₀ hJ₁ hlenβ hlenβ (OrderIso.refl J₀).toOrderEmbedding
    (OrderIso.refl J₁).toOrderEmbedding
  rw [ev₀, ev₁] at H
  have hβχ : #β ≤ χ := hβlam.trans hlamχ.le
  exact (diagEq_sumComm _ _ _ _).2 (W.diagram_trans _ _ _ _ _ _
    (hz₀ hβχ (fun b => N.occ hμ I hI (t b)))
    (W.diagram_trans _ _ _ _ _ _ H (W.diagram_symm _ _ _ _
      (hz₁ hβχ (fun b => N.occ hμ I hI (t b))))))

end

end AEC.General
