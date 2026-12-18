/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedStep
public import LeanPool.AbstractElementaryCategoricity.Section6.General615Designated
public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport

/-!
# Uniform testing over designated sorts (Theorem 9.8, text.md:246)

"The boundary of K, in a well-ordered chart of K, is a natural collection of term sorts. The
types of these two tuples over K have order placements by the one-dimensional calculus.
Proposition 6.3 restricted to this natural boundary layout therefore gives equality over every
bounded boundary test."

Generic in a working package `W`: for two bounded tuples in same-level extensions of an object
`A`, agreement of their diagrams over the lists of at most `G σ` occurrences of `A` at the
designated vertices gives agreement over every bounded such list. This is the designated form
of Lemma 6.5's testing sentence (`general_65_testing_wellOrdered_designated`) read in a
well-ordered chart of `A`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Uniform testing over the designated vertices at one level.** Two tuples of length at most
`σ` in same-level extensions `B₀`, `B₁` of `A` which have equal diagrams over every list of at
most `G σ` occurrences of `A` at the vertices `𝒱` have equal diagrams over every bounded such
list. -/
def DesignatedTestAt (W : WorkingScheme K S) (𝒱 : Set S.Vertex) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (G : Cardinal.{u} → Cardinal.{u}) : Prop :=
  ∀ (A B₀ B₁ : W.Object μ hμ)
    (f₀ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B₁)),
    W.permitted (X := A) (Y := B₀) f₀ → W.permitted (X := A) (Y := B₁) f₁ →
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → σ < μ → ∀ {α : Type u}, #α ≤ σ →
    ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀))
      (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
      (∀ {β : Type u} (t : β → Occurrence K S (W.asSystem hμ A)),
        (∀ b, (t b).1 ∈ 𝒱) → #β ≤ G σ →
        W.DiagramEq (X := B₀) (Y := B₁) (Sum.elim (fun i => f₀.mapOcc (t i)) d₀)
          (Sum.elim (fun i => f₁.mapOcc (t i)) d₁)) →
      ∀ {β : Type u} (t : β → Occurrence K S (W.asSystem hμ A)),
        (∀ b, (t b).1 ∈ 𝒱) → #β < μ →
        W.DiagramEq (X := B₀) (Y := B₁) (Sum.elim (fun i => f₀.mapOcc (t i)) d₀)
          (Sum.elim (fun i => f₁.mapOcc (t i)) d₁)

/-- **Uniform testing over designated vertices holds at sufficiently closed levels**, with a
testing bound `G` under which those levels are closed. -/
theorem designated_testing (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (hE : EligibleSubclass W.eligible W.eligible) (𝒱 : Set S.Vertex) :
    ∃ (G : Cardinal.{u} → Cardinal.{u}) (T : Set Cardinal.{u}),
      EligibleSubclass W.eligible T ∧ (∀ σ, σ ≤ G σ) ∧
      ∀ μ (hμ : μ ∈ W.eligible), μ ∈ T →
        ℵ₀ < μ ∧ (∀ σ, ℵ₀ ≤ σ → σ < μ → G σ < μ) ∧ DesignatedTestAt W 𝒱 hμ G := by
  classical
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨g, -, -, hT⟩ := N.natRel.exists_designatedTester (designatedParts fs 𝒱)
  let G : Cardinal.{u} → Cardinal.{u} := fun σ => g σ ⊔ σ ⊔ labelSup fs
  let P := singleModelDataOfCategorical K
  let C : General.LevelClosure W W.eligible := ⟨P, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem P W.eligible hE.2.1 hE.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem P W.eligible hE.2.1 hE.2.2 κ).2⟩⟩
  let Sclosed := testingClosed C G
  have hS : EligibleSubclass W.eligible Sclosed := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hE.2.2 G⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P W.eligible hE.2.1 hE.2.2 G κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨G, eligibleTail Sclosed (Order.succ (labelSup fs)), hS.tail _,
    fun σ => le_sup_right.trans le_sup_left, ?_⟩
  intro μ hμ hμT
  have hμC : μ ∈ C.tail := hμT.1.1
  have hμ0 : ℵ₀ < μ := hμT.1.2.1
  have hcl : ∀ σ, ℵ₀ ≤ σ → σ < μ → G σ < μ := hμT.1.2.2
  refine ⟨hμ0, hcl, ?_⟩
  have hlabμ : labelSup fs < μ := (Order.lt_succ _).trans_le hμT.2
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
  let I := lvlOrder μ
  have hI : #I = μ := mk_lvlOrder hμ0.le
  have : Fact (IsPadded I) := ⟨ret_padded _⟩
  let κ : I → Fin 1 := fun _ => 0
  have hκ : Monotone κ := fun _ _ _ => le_rfl
  have clause : DesignatedTestingClause (designatedParts fs 𝒱) N hμ G hI κ :=
    general_65_testing_wellOrdered_designated hW.core C N (designatedParts fs 𝒱) hT hμC hμ0
      hlab hI κ hκ
  intro A B₀ B₁ f₀ f₁ hf₀ hf₁ σ hσ hσμ α hα d₀ d₁ hsmall β t ht hβ
  -- a well-ordered chart of `A`
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans hμ0
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso (N.pres hμ I hI) A _ _ h0).1
    (W.diagram_empty (N.pres hμ I hI) A)
  have hψp := W.structural_iso _ _ ψ hψ
  have hψb := W.isStructIso_bijective _ _ ψ hψ
  have hterm : ∀ o : Occurrence K S (W.asSystem hμ A),
      ∃ τ : SupportTerm (SigLab fs) (sigArity fs) I, ψ.mapOcc (N.occ hμ I hI τ) = o := by
    intro o
    obtain ⟨x, hx⟩ := (hψb o.1).2 o.2
    obtain ⟨τ, hτ⟩ := N.exists_termRep hμ I hI ⟨o.1, x⟩
    refine ⟨τ, ?_⟩
    rw [hτ]
    exact Sigma.ext rfl (heq_of_eq hx)
  choose rep hrep using hterm
  have hsmall' : ∀ {β : Type u} (t : β → SupportTerm (SigLab fs) (sigArity fs) I),
      (∀ b, Designated (designatedParts fs 𝒱) κ (t b)) → #β ≤ G σ →
      W.DiagramEq (X := B₀) (Y := B₁)
        (Sum.elim (fun i => occMap (ψ.comp f₀) (N.occ hμ I hI (t i))) d₀)
        (Sum.elim (fun i => occMap (ψ.comp f₁) (N.occ hμ I hI (t i))) d₁) := by
    intro β t ht hβ
    refine hsmall (fun b => ψ.mapOcc (N.occ hμ I hI (t b))) (fun b => ?_) hβ
    obtain ⟨Q, hQ, hl, -⟩ := ht b
    rw [Set.mem_singleton_iff.mp hQ] at hl
    exact hl
  have hdes : ∀ b, Designated (designatedParts fs 𝒱) κ (rep (t b)) := by
    intro b
    have hl : (rep (t b)).label.1 = (t b).1 := congrArg Sigma.fst (hrep (t b))
    exact ⟨_, Set.mem_singleton _, by change (rep (t b)).label.1 ∈ 𝒱; rw [hl]; exact ht b,
      fun _ => Set.mem_univ _⟩
  have key := (clause (ψ.comp f₀) (ψ.comp f₁) (W.comp _ _ hψp hf₀) (W.comp _ _ hψp hf₁)
    hσ (hcl σ hσ hσμ) hα d₀ d₁).2 hsmall' (fun b => rep (t b)) hdes hβ
  refine W.diagramEq_congr key ?_ ?_
  · rintro (i | i)
    · exact congrArg f₀.mapOcc (hrep (t i))
    · rfl
  · rintro (i | i)
    · exact congrArg f₁.mapOcc (hrep (t i))
    · rfl

end
end AEC
