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

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:367-373
- step: A known product of the p^B has this same joint diagram with Z: products of free lifts are
  free lifts of products, and one may restrict the resulting type to M₀ together with Z.
- excerpt: A known product of the $ p^{B}$ has this same joint diagram with Z: products of free
  lifts are free lifts of products, and one may restrict the resulting type to $ M_{0}$ together
  with Z.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A known product of the `p^B` (successive free realizations over models containing `B` and the
preceding entries) has product with any test `Z ⊆ B` of size at most `λ₀` over `M₀`: restrict to
a λ₀-section of `B` containing `M₀` and `Z`. -/
theorem infra_10_7_st_known (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (N₀ : Model K.τ)
    (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier) (ys : List N₀.carrier)
    (hN₀ : K.Mem N₀) (hg₀ : K.Strong g₀)
    (hreal : ∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y)
    (hwit : ∀ i : Fin ys.length,
      ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
        (b : Language.Embedding K.τ B.M.carrier M'.carrier),
        K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
        (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
        ∀ y, k y ≠ ys.get i)
    (β : Type u) (Z : β → B.M.carrier) (hZ : #β ≤ D.lam0) :
    HasProductWithOverM0 D B g₀ ys Z := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hBc : D.lam0 ≤ Model.card B.M := by
    rw [← hM0c]; exact Cardinal.mk_le_of_injective B.copy.injective
  -- a λ₀-section `A` of `B` containing `M₀` and `Z`
  obtain ⟨A, sA, hA, hsA, hAc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M hB
    hBc (Set.range B.copy ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact (Cardinal.mk_range_le).trans hM0c.le
      · exact (Cardinal.mk_range_le).trans hZ)
  have hcopy : ∀ m, ∃ y, sA y = B.copy m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
  let fa := factorEmbedding B.copy sA hcopy
  have hfa : K.Strong fa := strongFactorEmbedding B.copy sA B.copy_strong hsA hcopy
  have hfac : ∀ m, sA (fa m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy sA hcopy)
  have hmap : ys.map (Language.Embedding.refl K.τ N₀.carrier) = ys := by
    exact List.ext_get (by simp) (fun n h1 h2 => by simp [Language.Embedding.refl_apply])
  refine ⟨N₀, Language.Embedding.refl K.τ N₀.carrier, A, fa, g₀.comp sA, hN₀,
    K.strong_refl _ hN₀, hA, hfa, K.strong_trans _ _ hsA hg₀, hAc, ?_, ?_, ?_⟩
  · intro m
    simp [Language.Embedding.refl_apply, hfac]
  · intro z
    obtain ⟨y, hy⟩ := hcov _ (Or.inr ⟨z, rfl⟩)
    exact ⟨y, by simp [Language.Embedding.refl_apply, hy]⟩
  · rw [hmap]
    have hcomp : (g₀.comp sA).comp fa = g₀.comp B.copy := by
      ext m; simp [hfac]
    refine ⟨fun y hy => hcomp ▸ hreal y hy, fun i => ?_⟩
    obtain ⟨M', k, b, hM', hk, hb, hkb, hprev, hout⟩ := hwit i
    have hM'c : D.lam0 ≤ Model.card M' :=
      hBc.trans (Cardinal.mk_le_of_injective b.injective)
    let pre : {j : Fin ys.length // j < i} → M'.carrier :=
      fun j => Classical.choose (hprev j.val j.property)
    obtain ⟨M'', c, hM'', hc, hM''c, hcov'⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf
      M' hM' hM'c (Set.range (b.comp sA) ∪ Set.range pre) (by
        refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
        · exact (Cardinal.mk_range_le).trans (by simpa [Model.card] using hAc.le)
        · exact ((Set.finite_range pre).mk_lt_aleph0.le).trans hinf)
    have hbA : ∀ x, ∃ y, c y = (b.comp sA) x := fun x => hcov' _ (Or.inl ⟨x, rfl⟩)
    refine ⟨M'', k.comp c, factorEmbedding (b.comp sA) c hbA, hM'', K.strong_trans _ _ hc hk,
      strongFactorEmbedding (b.comp sA) c (K.strong_trans _ _ hsA hb) hc hbA, hM''c, ?_, ?_, ?_⟩
    · intro x
      have := congrArg (fun e => e x) (factorEmbedding_comp (b.comp sA) c hbA)
      simp only [Language.Embedding.comp_apply] at this ⊢
      rw [this, hkb]
    · intro j hj
      obtain ⟨y, hy⟩ := hcov' _ (Or.inr ⟨⟨j, hj⟩, rfl⟩)
      refine ⟨y, ?_⟩
      simp only [Language.Embedding.comp_apply, hy]
      exact Classical.choose_spec (hprev j hj)
    · intro y
      exact hout (c y)

end
end AEC
