/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:289-296
- step: For any such parameter set Z ⊆ B, choose M₀ ≤_K A ≤_K B of size λ₀ containing Z. Both types
  restrict to nonalgebraic extensions of p₀ over A and are equal there by Proposition 10.2. Their
  diagrams on Z are consequently equal.
- excerpt: To prove uniqueness, take two nonalgebraic extensions over B. A distinguishing test for
  singleton types may be chosen with a fixed bound below $λ_{0}.$ For any such parameter set Z ⊆ B,
  choose $ M_{0} \leq_K A \leq_K B $ of size $λ_{0}$ containing Z. Both types restrict to
  nonalgebraic extensions of $ p_{0}$ over A and are equal there by Proposition 10.2. Their
  diagrams on Z are consequently equal.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Two nonalgebraic singletons over a pointed object `B` extending the copy of `p₀` have the same
joint diagram with every test `Z ⊆ B` of size below λ₀: restrict both to a λ₀-section `A` of `B`
containing `M₀` and `Z`, where Proposition 10.2 identifies them. -/
theorem infra_10_6_pB_restrict (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (C : PointedCopies D W) :
    ∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      ∀ (β : Type u), #β < D.lam0 →
        ∀ (Z : β → ((W.asSystem hμ B).obj PUnit.unit).carrier) (i : q₁.idx),
          JointAgree (singleModelDataOfCategorical K).D D.lam0
            (fun _ : Fin 1 => (q₁.val i).2) (fun _ : Fin 1 => (q₂.val (e i)).2)
            (q₁.incl.onVertex PUnit.unit ∘ Z) (q₂.incl.onVertex PUnit.unit ∘ Z) := by
  classical
  intro μ hμ B q₁ q₂ e hn1 hn2 hx1 hx2 β hβ Z i
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  let Bm := (W.asSystem hμ B).obj PUnit.unit
  have hBm : K.Mem Bm := (W.asSystem hμ B).inK _
  have hBc : D.lam0 ≤ Model.card Bm := by
    rw [show Model.card Bm = μ from W.vertex_card hμ B PUnit.unit]; exact (hlev μ hμ).le
  obtain ⟨A, sA, hA, hsA, hAc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf Bm hBm
    hBc (Set.range (C.copy B) ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans D.card_eq.le
      · exact Cardinal.mk_range_le.trans hβ.le)
  have hcm : ∀ m, ∃ y, sA y = C.copy B m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
  let fa := factorEmbedding (C.copy B) sA hcm
  have hfa : K.Strong fa := strongFactorEmbedding (C.copy B) sA (C.strong B) hsA hcm
  have hfam : ∀ m, sA (fa m) = C.copy B m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp (C.copy B) sA hcm)
  let H₁ := (W.asSystem q₁.hν q₁.host).obj PUnit.unit
  let H₂ := (W.asSystem q₂.hν q₂.host).obj PUnit.unit
  have hH₁ : K.Mem H₁ := (W.asSystem q₁.hν q₁.host).inK _
  have hH₂ : K.Mem H₂ := (W.asSystem q₂.hν q₂.host).inK _
  let ι₁ := q₁.incl.onVertex PUnit.unit
  let ι₂ := q₂.incl.onVertex PUnit.unit
  have hι₁ : K.Strong ι₁ := q₁.incl.onVertex_strong _
  have hι₂ : K.Strong ι₂ := q₂.incl.onVertex_strong _
  have hH₁c : D.lam0 ≤ Model.card H₁ := by
    rw [show Model.card H₁ = q₁.ν from W.vertex_card q₁.hν q₁.host PUnit.unit]
    exact (hlev _ q₁.hν).le
  have hH₂c : D.lam0 ≤ Model.card H₂ := by
    rw [show Model.card H₂ = q₂.ν from W.vertex_card q₂.hν q₂.host PUnit.unit]
    exact (hlev _ q₂.hν).le
  -- λ₀-sections of the hosts containing the image of `A` and the realization (aec.tex 2802: "A
  -- type over an object at a smaller eligible level is computed in a section of that level")
  have hsec : ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : D.lam0 ≤ Model.card H)
      (ι : Language.Embedding K.τ Bm.carrier H.carrier) (hι : K.Strong ι) (x : H.carrier),
      ∃ (S : Model K.τ) (t : Language.Embedding K.τ S.carrier H.carrier)
        (k : Language.Embedding K.τ A.carrier S.carrier) (x' : S.carrier),
        K.Mem S ∧ K.Strong t ∧ Model.card S = D.lam0 ∧ t.comp k = ι.comp sA ∧ t x' = x ∧
          K.Strong k := by
    intro H hH hHc ι hι x
    obtain ⟨S, t, hS, ht, hSc, hcovS⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf H hH hHc
      (Set.range (ι.comp sA) ∪ {x}) (by
        refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
        · exact Cardinal.mk_range_le.trans hAc.le
        · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hinf)
    have hk : ∀ y, ∃ z, t z = (ι.comp sA) y := fun y => hcovS _ (Or.inl ⟨y, rfl⟩)
    obtain ⟨x', hx'⟩ := hcovS x (Or.inr rfl)
    exact ⟨S, t, factorEmbedding (ι.comp sA) t hk, x', hS, ht, hSc, factorEmbedding_comp _ _ hk,
      hx', strongFactorEmbedding (ι.comp sA) t (K.strong_trans _ _ hsA hι) ht hk⟩
  obtain ⟨S₁, t₁, k₁, x₁, hS₁, ht₁, hS₁c, hk₁, hx₁, hk₁s⟩ := hsec H₁ hH₁ hH₁c ι₁ hι₁ (q₁.val i).2
  obtain ⟨S₂, t₂, k₂, x₂, hS₂, ht₂, hS₂c, hk₂, hx₂, hk₂s⟩ :=
    hsec H₂ hH₂ hH₂c ι₂ hι₂ (q₂.val (e i)).2
  have hreal : ∀ (H S : Model K.τ) (hH : K.Mem H) (hS : K.Mem S)
      (t : Language.Embedding K.τ S.carrier H.carrier) (ht : K.Strong t)
      (k : Language.Embedding K.τ A.carrier S.carrier) (hks : K.Strong k)
      (ι : Language.Embedding K.τ Bm.carrier H.carrier) (hk : t.comp k = ι.comp sA)
      (x : H.carrier) (x' : S.carrier) (hx : t x' = x),
      D.realizes H (ι.comp (C.copy B)) x → D.realizes S (k.comp fa) x' := by
    intro H S hH hS t ht k hks ι hk x x' hx hr
    have e : t.comp (k.comp fa) = ι.comp (C.copy B) := by
      ext m
      have h1 := congrArg (fun f => f (fa m)) hk
      simp only [Language.Embedding.comp_apply] at h1 ⊢
      rw [h1, hfam]
    rw [← e, ← hx] at hr
    exact (D.realizes_strong hD (k.comp fa) t hS hH (K.strong_trans _ _ hfa hks) ht x').mp hr
  have r1 := hreal H₁ S₁ hH₁ hS₁ t₁ ht₁ k₁ hk₁s ι₁ hk₁ _ x₁ hx₁ (hx1 i)
  have r2 := hreal H₂ S₂ hH₂ hS₂ t₂ ht₂ k₂ hk₂s ι₂ hk₂ _ x₂ hx₂ (hx2 (e i))
  have o1 : ∀ y, k₁ y ≠ x₁ := by
    intro y hy
    apply hn1 i (sA y)
    have h1 := congrArg (fun f => f y) hk₁
    simp only [Language.Embedding.comp_apply] at h1
    change ι₁ (sA y) = _
    rw [← h1, hy, hx₁]
  have o2 : ∀ y, k₂ y ≠ x₂ := by
    intro y hy
    apply hn2 (e i) (sA y)
    have h1 := congrArg (fun f => f y) hk₂
    simp only [Language.Embedding.comp_apply] at h1
    change ι₂ (sA y) = _
    rw [← h1, hy, hx₂]
  obtain ⟨N, h1, h2, hN, hh1, hh2, hx, hagr⟩ := D.unique_ext A fa S₁ S₂ k₁ k₂ x₁ x₂ hA hfa hAc
    hS₁ hS₂ hS₁c hS₂c hk₁s hk₂s r1 r2 o1 o2
  -- the test `Z` lies in the image of `A`
  have hZA : ∀ z, ∃ y, sA y = Z z := fun z => hcov _ (Or.inr ⟨z, rfl⟩)
  let zA : β → A.carrier := fun z => Classical.choose (hZA z)
  have hzA : ∀ z, sA (zA z) = Z z := fun z => Classical.choose_spec (hZA z)
  have hSc : ∀ (S : Model K.τ), Model.card S = D.lam0 →
      ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 → (singleModelDataOfCategorical K).D.t ρ ≤ Model.card S :=
    fun S hS ρ h0 hρ => hS ▸ (hD0.closedLevel.t_lt h0 hρ).le
  have hNc : D.lam0 ≤ Model.card N := hS₁c.symm.le.trans (Cardinal.mk_le_of_injective h1.injective)
  have JA := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0 t₁ ht₁
    (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => (q₁.val i).2) (fun _ => hx₁)
    (k₁ ∘ zA) (ι₁ ∘ Z) (fun z => by
      have h := congrArg (fun f => f (zA z)) hk₁
      simp only [Language.Embedding.comp_apply, Function.comp_apply] at h ⊢
      rw [h, hzA])
  have JB := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0 h1 hh1
    (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => h1 x₁) (fun _ => rfl)
    (k₁ ∘ zA) (fun z => h1 (k₁ (zA z))) (fun z => rfl)
  have JC := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0 h2 hh2
    (fun _ : Fin 1 => x₂) (fun _ : Fin 1 => h1 x₁) (fun _ => hx.symm)
    (k₂ ∘ zA) (fun z => h1 (k₁ (zA z))) (fun z => (hagr (zA z)).symm)
  have JD := JointAgree.of_strong (SD := (singleModelDataOfCategorical K).D) D.lam0 t₂ ht₂
    (fun _ : Fin 1 => x₂) (fun _ : Fin 1 => (q₂.val (e i)).2) (fun _ => hx₂)
    (k₂ ∘ zA) (ι₂ ∘ Z) (fun z => by
      have h := congrArg (fun f => f (zA z)) hk₂
      simp only [Language.Embedding.comp_apply, Function.comp_apply] at h ⊢
      rw [h, hzA])
  have JBC := JB.trans hN (fun ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hNc) JC.symm
  exact (JA.symm.trans hS₁ (hSc S₁ hS₁c) JBC).trans hS₂ (hSc S₂ hS₂c) JD

end
end AEC
