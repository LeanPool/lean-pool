/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemTransferFwd
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-113
- step: product clause (step): a realization of p₀ outside a size-λ₀ section extends a product
  there.
- excerpt: aec.tex 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then
  realize $ q^{B} $ in a further extension"; 3941 (Proposition 10.2) "there is exactly one
  nonalgebraic extension of $ p_{0}.$ This extension is its free lift."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
- note: proof (Dec 15): move the product into N (`infra_10_3_sem_transfer_fwd`), take a
  Löwenheim-Skolem section T of N' around N and the new point, carry the product to T, and extend
  it there with witness amalgam T itself and base N.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀
  does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the
  clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N N' : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (g : Language.Embedding K.τ N.carrier N'.carrier) (xs : List N.carrier) (x : N'.carrier),
      K.Mem N → K.Mem N' → K.Strong f → K.Strong g → Model.card N = D.lam0 →
      D.SemProduct N f xs → D.realizes N' (g.comp f) x → (∀ y, g y ≠ x) →
      D.SemProduct N' (g.comp f) (xs.map g ++ [x]) := by
  intro N N' f g xs x hN hN' hf hg hcard hp hx hout
  have hcl := hD0.closedLevel
  have hpN : D.SemProductIn N f xs := by
    rcases hp with rfl | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, rfl⟩
    · exact .nil
    · have h1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S N fS s ys hS hN hfS hs hSc hcard hp
      have he : s.comp fS = f := by
        ext m
        exact hsf m
      rwa [he] at h1
  have hNc : D.lam0 ≤ Model.card N' := by
    rw [← hcard]
    exact Cardinal.mk_le_of_injective g.injective
  obtain ⟨T, u, hT, hu, hTc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hcl.ls_lt.le
    hcl.inf N' hN' hNc (Set.range g ∪ {x}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hcard.le
      · rw [Cardinal.mk_singleton]
        exact Cardinal.one_le_aleph0.trans hcl.inf)
  have c1 : ∀ y, ∃ z, u z = g y := fun y => hcov _ (Or.inl ⟨y, rfl⟩)
  obtain ⟨x', hx'⟩ := hcov x (Or.inr (Set.mem_singleton x))
  obtain ⟨g', hg's, hg'⟩ : ∃ g' : Language.Embedding K.τ N.carrier T.carrier,
      K.Strong g' ∧ ∀ y, u (g' y) = g y :=
    ⟨_, strongFactorEmbedding g u hg hu c1, fun y => congrArg (fun e =>
      e y) (factorEmbedding_comp g u c1)⟩
  have hpT := infra_10_3_sem_transfer_fwd K D hD0 hreal N T f g' xs hN hT hf hg's hcard hTc hpN
  have hug : u.comp (g'.comp f) = g.comp f := by
    ext m
    exact hg' (f m)
  have hxT : D.realizes T (g'.comp f) x' := by
    rw [hreal T N' (g'.comp f) u x' hT hN' (K.strong_trans _ _ hf hg's) hu, hug, hx']
    exact hx
  have hnew : D.SemProductIn T (g'.comp f) (xs.map g' ++ [x']) :=
    .snoc _ _ hpT hxT ⟨T, Language.Embedding.refl K.τ T.carrier, N, f, g', hT, hN,
      K.strong_refl T hT, hf, hg's, hcard, by ext m; rfl,
      fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact ⟨z, rfl⟩,
      fun d hd => hout d (by
        rw [← hg' d, ← hx']
        exact congrArg u hd)⟩
  refine Or.inr ⟨T, u, g'.comp f, xs.map g' ++ [x'], hT, hu, K.strong_trans _ _ hf hg's, hTc,
    fun m => hg' (f m), hnew, ?_⟩
  have hfun : (⇑u ∘ ⇑g') = ⇑g := funext hg'
  rw [List.map_append, List.map_map, List.map_singleton, hx', hfun]

end
end AEC
