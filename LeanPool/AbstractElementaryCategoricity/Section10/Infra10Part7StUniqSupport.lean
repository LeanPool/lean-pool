/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.Results
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevelTypes

/-!
# Support for `infra_10_7_st_uniq` (aec.tex 4084)

Small facts used to compare products of copies of `p₀` through λ₀-sections:
* `MinimalData.realizes_strong`: strong maps over `M₀` preserve and reflect realizing `p₀`
  (Definition 10.3: "Strong embeddings over M₀ preserve and reflect both membership in P").
* `JointAgree.of_strong_list`: a strong embedding carrying one list and test onto another
  identifies their joint diagrams (Prop 4.2, `StableDiagram.of_strong`).
* `IsProductOverModel.restrict`: a product over a λ₀-model is a product over any λ₀-model strong
  in it (restriction of parameters).
* `exists_section_two`: two κ-models strong in `W` lie in one κ-section of `W` (Löwenheim–Skolem
  and coherence; aec.tex 4054 "Two sections lie in a third section of size λ₀").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem MinimalData.realizes_strong {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) {M N : Model K.τ} (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hM : K.Mem M) (hN : K.Mem N)
    (hf : K.Strong f) (hg : K.Strong g) (x : M.carrier) :
    D.realizes N (g.comp f) (g x) ↔ D.realizes M f x := by
  have h := hD.map_strong M N f g [x] hM hN hf hg
  simp only [List.map_cons, List.map_nil] at h
  rw [← D.singleton N, ← D.singleton M]
  exact h.symm

theorem JointAgree.of_strong {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    (lam : Cardinal.{u}) {n : ℕ} {β : Type u} {M N : Model K.τ}
    (f : Language.Embedding K.τ M.carrier N.carrier) (hf : K.Strong f)
    (x : Fin n → M.carrier) (y : Fin n → N.carrier) (hxy : ∀ i, f (x i) = y i)
    (Zm : β → M.carrier) (Zn : β → N.carrier) (hZ : ∀ b, f (Zm b) = Zn b) :
    JointAgree SD lam x y Zm Zn := by
  intro ρ h0 hρ hj hM hN hc1 hc2
  refine SD.of_strong hj hM hN hc1 hc2 _ _ f h0 hf ?_
  intro i
  cases i with
  | inl i => simp [hxy]
  | inr b => simp [hZ]

theorem JointAgree.of_strong_list {K : AbstractElementaryClass.{u}} {SD : StableDiagram K}
    (lam : Cardinal.{u}) {n : ℕ} {β : Type u} {M N : Model K.τ}
    (f : Language.Embedding K.τ M.carrier N.carrier) (hf : K.Strong f)
    (l1 : List M.carrier) (l2 : List N.carrier) (h1 : l1.length = n) (h2 : l2.length = n)
    (hl : l1.map f = l2) (Zm : β → M.carrier) (Zn : β → N.carrier)
    (hZ : ∀ b, f (Zm b) = Zn b) :
    JointAgree SD lam (l1.get ∘ Fin.cast h1.symm) (l2.get ∘ Fin.cast h2.symm) Zm Zn := by
  subst hl
  intro ρ h0 hρ hj hM hN hc1 hc2
  refine SD.of_strong hj hM hN hc1 hc2 _ _ f h0 hf ?_
  intro i
  cases i with
  | inl i => simp
  | inr b => simp [hZ]

theorem IsProductOverModel.restrict {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {A P Q : Model K.τ} {fP : Language.Embedding K.τ D.M0.carrier P.carrier}
    {e : Language.Embedding K.τ P.carrier Q.carrier} {w : List Q.carrier}
    (hw : IsProductOverModel D fP e w) {fa : Language.Embedding K.τ D.M0.carrier A.carrier}
    (c : Language.Embedding K.τ A.carrier P.carrier) (hcs : K.Strong c)
    (hc : ∀ m, c (fa m) = fP m) : IsProductOverModel D fa (e.comp c) w := by
  have hcomp : (e.comp c).comp fa = e.comp fP := by
    ext m; simp [hc]
  refine ⟨fun x hx => hcomp ▸ hw.1 x hx, fun i => ?_⟩
  obtain ⟨M', k, b, hM', hk, hb, hM'c, hkb, hprev, hout⟩ := hw.2 i
  exact ⟨M', k, b.comp c, hM', hk, K.strong_trans _ _ hcs hb, hM'c, fun x => by simp [hkb],
    hprev, hout⟩

theorem exists_section_two (K : AbstractElementaryClass.{u}) (κ : Cardinal.{u})
    (hls : ls K ≤ κ) (hinf : aleph0 ≤ κ) {W M1 M2 : Model K.τ} (hW : K.Mem W)
    (f1 : Language.Embedding K.τ M1.carrier W.carrier)
    (f2 : Language.Embedding K.τ M2.carrier W.carrier) (hf1 : K.Strong f1) (hf2 : K.Strong f2)
    (h1 : Model.card M1 = κ) (h2 : Model.card M2 = κ) :
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier W.carrier)
      (f1' : Language.Embedding K.τ M1.carrier S.carrier)
      (f2' : Language.Embedding K.τ M2.carrier S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong f1' ∧ K.Strong f2' ∧ Model.card S = κ ∧
      (∀ x, s (f1' x) = f1 x) ∧ ∀ x, s (f2' x) = f2 x := by
  have hWc : κ ≤ Model.card W := by
    rw [← h1]; exact Cardinal.mk_le_of_injective f1.injective
  obtain ⟨S, s, hS, hs, hSc, hcov⟩ := exists_strong_hull_exact_card K κ hls hinf W hW hWc
    (Set.range f1 ∪ Set.range f2) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans h1.le
      · exact Cardinal.mk_range_le.trans h2.le)
  have c1 : ∀ x, ∃ y, s y = f1 x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
  have c2 : ∀ x, ∃ y, s y = f2 x := fun x => hcov _ (Or.inr ⟨x, rfl⟩)
  exact ⟨S, s, factorEmbedding f1 s c1, factorEmbedding f2 s c2, hS, hs,
    strongFactorEmbedding f1 s hf1 hs c1, strongFactorEmbedding f2 s hf2 hs c2, hSc,
    fun x => congrArg (fun e => e x) (factorEmbedding_comp f1 s c1),
    fun x => congrArg (fun e => e x) (factorEmbedding_comp f2 s c2)⟩

end
end AEC
