/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), composition of arrows
- excerpt: aec.tex 4362 "Arrows compose"; 4366 "Composition follows from the relative independence
  criterion."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_comp (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Comp D n L μ := by
  -- aec.tex 4366 "Composition follows from the relative independence criterion": both arrows
  -- preserve relative independence (Lemma 11.4), hence so does the composite, which is therefore
  -- an arrow (Lemma 11.4: partitions extend along preserving embeddings).
  refine ⟨D.lam0, fun μ hμ X Y Z PX PY PZ hX f g => ?_⟩
  have hXL : X.LargeVertices D := hX.largeVertices hμ
  have hYL : Y.LargeVertices D := fun t =>
    (hXL t).trans (Cardinal.mk_le_of_injective (f.onVertex t).injective)
  have hZL : Z.LargeVertices D := fun t =>
    (hYL t).trans (Cardinal.mk_le_of_injective (g.onVertex t).injective)
  let e : PointedSystemEmb PX PZ :=
    { onVertex := fun t => (g.onVertex t).comp (f.onVertex t)
      onVertex_strong := fun t => K.strong_trans _ _ (f.onVertex_strong t) (g.onVertex_strong t)
      comm := fun {s t} h => Language.Embedding.ext fun x => by
        have h1 := DFunLike.congr_fun (f.comm h) x
        have h2 := DFunLike.congr_fun (g.comm h) (f.onVertex s x)
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
      pointed := fun t => Language.Embedding.ext fun m => by
        have h1 := DFunLike.congr_fun (f.pointed t) m
        have h2 := DFunLike.congr_fun (g.pointed t) m
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [h1, h2] }
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    have h1 := PointedSystemMap.preservesRelIndep K D hD hls0 hXL hYL f t F hFfin hF
    have h2 := PointedSystemMap.preservesRelIndep K D hD hls0 hYL hZL g t _ (hFfin.image _) h1
    rwa [Set.image_image] at h2
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Z PX PZ hXL hZL e hpres
    X.piece PX.piece_witnessing
  let h : PointedSystemMap PX PZ :=
    { onVertex := e.onVertex
      onVertex_strong := e.onVertex_strong
      comm := e.comm
      pointed := e.pointed
      extends_witness := ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨h, fun t => rfl⟩

end
end AEC
