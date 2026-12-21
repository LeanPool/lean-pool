/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:627-629
- step: stacking complementary pieces: pieces over X in V and over V in V' give pieces over X in V'.
- excerpt: aec.tex 4494 "Extend chosen basis pieces at every step. Hence along every branch all
  marked coordinates, at their respective labels, lie in complementary pieces over the initial X."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Complementary pieces stack along a composite (aec.tex 4494): pieces `extra` of `X → V` and
`extra'` of `V → V'` give pieces `kg(extra) ∪ extra'` of `X → V'`, and the two parts are
disjoint. -/
theorem infra_11_10_tb_fresh_stack {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X V V' : GeometricSystem K n L} (g : GeometricArrow K X V)
    (kg : GeometricArrow K V V') (gc : GeometricArrow K X V')
    (hgc : ∀ t, (kg.onVertex t).comp (g.onVertex t) = gc.onVertex t)
    (extra : ∀ s, s ∈ L → Set (V.vertex s).carrier)
    (extra' : ∀ s, s ∈ L → Set (V'.vertex s).carrier)
    (h1 : IsPieceExtension g extra) (h2 : IsPieceExtension kg extra') :
    IsPieceExtension gc (fun s hs => kg.onVertex s '' extra s hs ∪ extra' s hs) ∧
      ∀ s (hs : s ∈ L), Disjoint (kg.onVertex s '' extra s hs) (extra' s hs) := by
  have himg : ∀ s (hs : s ∈ L), gc.onVertex s '' X.piece s hs =
      kg.onVertex s '' (g.onVertex s '' X.piece s hs) := by
    intro s hs
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => (DFunLike.congr_fun (hgc s) x).symm)
  have hdis : ∀ s (hs : s ∈ L), Disjoint (kg.onVertex s '' extra s hs) (extra' s hs) := by
    intro s hs
    refine (h2 s hs).1.mono_left (Set.image_mono ?_)
    rw [← (h1 s hs).2]
    exact Set.subset_union_right
  refine ⟨fun s hs => ⟨?_, ?_⟩, hdis⟩
  · rw [himg s hs]
    refine Disjoint.union_right ?_ ?_
    · exact (Set.disjoint_image_iff (kg.onVertex s).injective).mpr (h1 s hs).1
    · refine (h2 s hs).1.mono_left (Set.image_mono ?_)
      rw [← (h1 s hs).2]
      exact Set.subset_union_left
  · rw [himg s hs, ← Set.union_assoc, ← Set.image_union, (h1 s hs).2, (h2 s hs).2]

end
end AEC
