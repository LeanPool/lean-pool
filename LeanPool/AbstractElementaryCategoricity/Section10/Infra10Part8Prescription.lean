/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Extract
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StTestingLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6Scheme

/-!
- result: Lemma 10.8 (Anchoring a singleton type)
- source: source/openai-tex/build/sections/10-geometry.tex:384-386
- step: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over A,
  a list c ⊆ A of length at most β can be named so that:
- excerpt: If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type over
  A, a list c ⊆ A of length at most β can be named so that:
- note: (Dec 8, interpretation, NOT a repair) levels in an unbounded countably sup-closed class `T`
  ("sufficiently closed"); `r^B` is computed at `B`'s level (aec.tex 2802; 457): the uniqueness
  hosts
  `N1`, `N2` and the existence host have `B`'s size. The prescription is the explicit majority
  rule `MajorityPrescribed` (aec.tex: "The prescription is the value attained by all but the
  permitted number of entries in D^K(c_i, z), for each test z of arity at most τ") at the uniform
  testing arity τ = `prescriptionArity K` (the singleton comparison size). The names are a
  Lemma 6.9 approximation list of `r` (`infra_10_8_extract`); a larger matching `B` receives the
  mixed free lift of `r` along a name-preserving strong map (bounded-diagram homogeneity,
  `StableDiagram.exists_named_embedding`), a smaller one the restriction of `r`; nonalgebraicity
  is Lemma 10.1 through the countable fibres of the names; uniqueness is the singleton comparison
  bound (`infra_10_7_st_testing_level`) fed by query matching over the names.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_8_prescription (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K)
    {β lam : Cardinal.{u}} (hβ : aleph0 ≤ β) (hβ0 : D.lam0 ≤ β) (hlam : SD.t β ≤ lam) :
    ∃ τ : Cardinal.{u}, aleph0 ≤ τ ∧ τ < D.lam0 ∧ ∃ T : Set Cardinal.{u},
    (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
    ∀ (A : PointedModel K D) (A' : Model K.τ)
      (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
      (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (_hAT : Model.card A.M ∈ T),
      K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
      ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β),
        τ < #ι ∧
        -- (2) the prescription at `A` is `r = tp(a/A)`
        MajorityPrescribed K D.lam0 τ c gA a ∧
        -- (1) a unique nonalgebraic prescribed type over every matching `B`
        (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
            (hBcard : lam ≤ Model.card B.M) (_hBT : Model.card B.M ∈ T),
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) →
            (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
              K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
              MajorityPrescribed K D.lam0 τ cB g b) ∧
            (∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
              K.Mem N → MajorityPrescribed K D.lam0 τ cB g b → ∀ x, g x ≠ b) ∧
            ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
              (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
              (b2 : N2.carrier),
              K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M →
                Model.card N2 = Model.card B.M →
              K.Strong g1 → K.Strong g2 →
              MajorityPrescribed K D.lam0 τ cB g1 b1 → MajorityPrescribed K D.lam0 τ cB g2 b2 →
              ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ Model.card N = Model.card B.M ∧
                h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
        -- (2) restriction along name-preserving arrows
        (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
          (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
          Model.card B.M ∈ T → Model.card B'.M ∈ T →
          K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
          ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
            MajorityPrescribed K D.lam0 τ cB' g b → MajorityPrescribed K D.lam0 τ cB (g.comp h) b) ∧
        -- (2) free lifting: queries matching over the names get the same prescribed answers
        (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
          (N N' : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
          (g' : Language.Embedding K.τ B'.M.carrier N'.carrier) (b : N.carrier) (b' : N'.carrier),
          K.Mem B.M → K.Mem B'.M → K.Mem N → K.Mem N' →
          D.lam0 ≤ Model.card B.M → D.lam0 ≤ Model.card B'.M → K.Strong g → K.Strong g' →
          MajorityPrescribed K D.lam0 τ cB g b → MajorityPrescribed K D.lam0 τ cB' g' b' →
          ∀ (γ : Type u), #γ ≤ τ → ∀ (Z : γ → B.M.carrier) (Z' : γ → B'.M.carrier),
            (∀ i, JointAgree (singleModelDataOfCategorical K).D D.lam0
              (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') →
            JointAgree (singleModelDataOfCategorical K).D D.lam0
              (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z')) ∧
        -- (3) the named diagram recurs at arbitrarily large closed levels
        ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
          (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
          Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
          SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
            (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  classical
  have hσ₀inf : aleph0 ≤ prescriptionArity K := prescriptionArity_aleph0_le K
  have hσ₀l : prescriptionArity K < D.lam0 := LamClosedLevel.prescriptionArity_lt hD0
  have hβt : β < SD.t β := le_add_self.trans_lt (SD.above β hβ)
  have hl0lam : D.lam0 < lam := (hβ0.trans_lt hβt).trans_le hlam
  have hTe := (lamClosedLevel_eligible K).tail lam
  refine ⟨prescriptionArity K, hσ₀inf, hσ₀l, eligibleTail {μ | LamClosedLevel K μ} lam, hTe.2.1,
    hTe.2.2, fun μ hμ => hμ.2, ?_⟩
  intro A A' gA a hA hAcard hAT hA' hgA ha
  have hLA : LamClosedLevel K (Model.card A.M) := hAT.1
  -- the names: an approximation list of `r` at `A` (Lemma 6.9) with its free lifts (Theorem 6.10)
  obtain ⟨ι, c, hιc, hpA, hlift⟩ := infra_10_8_extract K D.lam0 hD0 A.M hA _ rfl hLA
    (hl0lam.trans_le hAcard) A' gA a hA' hgA
  have hι : #(ι ⊕ D.M0.carrier) ≤ β := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hιc]
    refine (Cardinal.add_le_of_le hD0.1.le (Order.succ_le_of_lt hσ₀l) ?_).trans hβ0
    exact D.card_eq.le
  have hτι : prescriptionArity K < #ι := by rw [hιc]; exact Order.lt_succ _
  have hι0 : aleph0 < #ι := hσ₀inf.trans_lt hτι
  have hA'c : D.lam0 ≤ Model.card A' :=
    (hl0lam.le.trans hAcard).trans (Cardinal.mk_le_of_injective gA.injective)
  have hfibA := MajorityPrescribed.fiber_le hD0 hσ₀inf hA' hA'c hpA ha
  refine ⟨ι, c, hι, hτι, hpA, ?_, ?_, ?_, ?_⟩
  · -- (1) existence, nonalgebraicity and uniqueness over a matching `B`
    intro B cB hB hBcard hBT hsame
    have hLB : LamClosedLevel K (Model.card B.M) := hBT.1
    have hBl0 : D.lam0 ≤ Model.card B.M := hl0lam.le.trans hBcard
    have hfibB := StableDiagram.fiber_le_of_same SD hι hA hB _ _ c cB A.copy B.copy hsame hfibA
    have hnonalg : ∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
        (b : N.carrier), K.Mem N → MajorityPrescribed K D.lam0 (prescriptionArity K) cB g b →
        ∀ x, g x ≠ b := fun N g b hN hp =>
      MajorityPrescribed.nonalg hD0 hσ₀inf hι0 hN
        (hBl0.trans (Cardinal.mk_le_of_injective g.injective)) hfibB hp
    refine ⟨?_, hnonalg, ?_⟩
    · rcases le_total (Model.card B.M) (Model.card A.M) with hle | hle
      · -- `B` no larger than `A`: embed `B` into `A` respecting the names and restrict `r`
        obtain ⟨f, hf, hfn⟩ := SD.exists_named_embedding hβ hι hB hA (hlam.trans hBcard)
          (hlam.trans hAcard) hLB.closedLevel.ls_lt.le hLB.categorical hle _ _
          (SD.symm hι hA hB _ _ _ _ hsame)
        have hfc : ∀ i, f (cB i) = c i := fun i => hfn (Sum.inl i)
        have hbnd : #(Set.range (gA.comp f) ∪ {a} : Set A'.carrier) ≤ Model.card B.M := by
          refine (Cardinal.mk_union_le _ _).trans
            (Cardinal.add_le_of_le hLB.1.le Cardinal.mk_range_le ?_)
          rw [Cardinal.mk_singleton]
          exact Cardinal.one_le_aleph0.trans hLB.1.le
        obtain ⟨NB, s, hNB, hs, hNBc, hcov⟩ := exists_strong_hull_exact_card K (Model.card B.M)
          hLB.closedLevel.ls_lt.le hLB.1.le A' hA'
          (hle.trans (Cardinal.mk_le_of_injective gA.injective)) _ hbnd
        have himg : ∀ x, ∃ y, s y = (gA.comp f) x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
        obtain ⟨b, hb⟩ := hcov a (Or.inr rfl)
        have hg : K.Strong (factorEmbedding (gA.comp f) s himg) :=
          strongFactorEmbedding _ s (K.strong_trans _ _ hf hgA) hs himg
        have hsg : s.comp (factorEmbedding (gA.comp f) s himg) = gA.comp f :=
          factorEmbedding_comp _ s himg
        refine ⟨NB, factorEmbedding (gA.comp f) s himg, b, hNB, hNBc, hg, fun x hx => ha (f x) ?_,
          ?_⟩
        · rw [← hb, ← hx]
          exact (DFunLike.congr_fun hsg x).symm
        · have h1 := MajorityPrescribed.comp f hfc hpA
          rw [← hsg, ← hb] at h1
          exact (MajorityPrescribed.map_iff hD0 s hs hNB hA' (by rw [hNBc]; exact hBl0) hA'c).mp h1
      · -- `B` at least as large: embed `A` into `B` respecting the names and freely lift `r`
        obtain ⟨f, hf, hfn⟩ := SD.exists_named_embedding hβ hι hA hB (hlam.trans hAcard)
          (hlam.trans hBcard) hLA.closedLevel.ls_lt.le hLA.categorical hle _ _ hsame
        obtain ⟨N, g, b, hN, hNc, hg, hp⟩ := hlift B.M hB hLB hle f hf
        have hfc : (fun i => f (c i)) = cB := funext fun i => hfn (Sum.inl i)
        rw [hfc] at hp
        exact ⟨N, g, b, hN, hNc, hg, hnonalg N g b hN hp, hp⟩
    · -- uniqueness: the singleton comparison bound, fed by query matching over the names
      intro N1 N2 g1 g2 b1 b2 hN1 hN2 hc1 hc2 hg1 hg2 hp1 hp2
      obtain ⟨N, h, h₀, hN, hh, hh₀, hNc, hcomm, hd⟩ := infra_10_7_st_testing_level K D hD0
        (Model.card B.M) hLB.closedLevel B.M N1 N2 rfl hc1 hc2 hB g1 g2 hN1 hN2 hg1 hg2 1
        (fun _ => b1) (fun _ => b2) (fun γ hγ Z =>
          MajorityPrescribed.jointAgree hD0 hσ₀inf hτι hB hB hN1 hN2 hBl0 hBl0 hg1 hg2 hp1 hp2
            hγ Z Z (fun i => JointAgree.refl _ _ _))
      exact ⟨N, h, h₀, hN, hh, hh₀, hNc, hd 0, hcomm⟩
  · -- (2) restriction along name-preserving arrows
    intro B B' cB cB' h _ _ _ _ hc N g b hp
    exact MajorityPrescribed.comp h hc hp
  · -- (2) query matching over the names
    intro B B' cB cB' N N' g g' b b' hB hB' hN hN' hBc hB'c hg hg' hp hp' γ hγ Z Z' hJ
    exact MajorityPrescribed.jointAgree hD0 hσ₀inf hτι hB hB' hN hN' hBc hB'c hg hg' hp hp' hγ
      Z Z' hJ
  · -- (3) recurrence: push `A` along the single-model chain to a larger level of `T`
    intro κ
    obtain ⟨μ, hκμ, hμT⟩ := hTe.2.1 (max κ (Model.card A.M))
    have hLμ : LamClosedLevel K μ := hμT.1
    have hAμ : Model.card A.M ≤ μ := (le_max_right _ _).trans hκμ
    obtain ⟨e⟩ := hLA.categorical.unique_model A.M
      ((singleModelDataOfCategorical K).G (Model.card A.M)) hA
      ((singleModelDataOfCategorical K).mem_G _) rfl
      ((singleModelDataOfCategorical K).card_G hLA.mem_eligible)
    let F : Language.Embedding K.τ A.M.carrier ((singleModelDataOfCategorical K).G μ).carrier :=
      ((singleModelDataOfCategorical K).lift hAμ).comp e.toEmbedding
    have hF : K.Strong F := K.strong_trans _ _ (strong_of_equiv K e hA)
      ((singleModelDataOfCategorical K).lift_strong hAμ)
    have hGμ : K.Mem ((singleModelDataOfCategorical K).G μ) :=
      (singleModelDataOfCategorical K).mem_G μ
    have hGc : Model.card ((singleModelDataOfCategorical K).G μ) = μ :=
      (singleModelDataOfCategorical K).card_G hLμ.mem_eligible
    let B : PointedModel K D :=
      { M := (singleModelDataOfCategorical K).G μ, copy := F.comp A.copy,
        copy_strong := K.strong_trans _ _ A.copy_strong hF,
        hasDiagram := D.Delta_strong _ _ _ F hA hGμ hF A.hasDiagram }
    have hBcard : lam ≤ Model.card B.M := by
      change lam ≤ Model.card ((singleModelDataOfCategorical K).G μ)
      rw [hGc]; exact hμT.2
    refine ⟨B, fun i => F (c i), hGμ, hBcard, ?_, ?_, ?_⟩
    · change Model.card ((singleModelDataOfCategorical K).G μ) ∈ _
      rw [hGc]; exact hμT
    · change κ ≤ Model.card ((singleModelDataOfCategorical K).G μ)
      rw [hGc]; exact (le_max_left _ _).trans hκμ
    · exact SD.of_strong hι hA hGμ _ _ _ _ F hβ hF (by rintro (i | m) <;> rfl)

end
end AEC
