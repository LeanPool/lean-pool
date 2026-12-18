/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), coherence of arrows
- excerpt: aec.tex 4362 "and satisfy coherence"; 4366 "For coherence, suppose X ⊆ Y, and both embed
  by arrows in Z. Independence over D_t(X) implies independence over D_t(Z), and hence over its
  subset D_t(Y). Componentwise coherence is the AEC coherence axiom."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_coherence (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Coherence D n L μ := by
  -- aec.tex 4366: "For coherence, suppose X ⊆ Y, and both embed by arrows in Z. Independence over
  -- D_t(X) implies independence over D_t(Z), and hence over its subset D_t(Y). Componentwise
  -- coherence is the AEC coherence axiom."
  refine ⟨D.lam0, fun μ hμ X Y Z PX PY PZ hX f g i hi hic hgi => ?_⟩
  have hXL : X.LargeVertices D := hX.largeVertices hμ
  have hYL : Y.LargeVertices D := fun t =>
    (hXL t).trans (Cardinal.mk_le_of_injective (i t).injective)
  have hZL : Z.LargeVertices D := fun t =>
    (hYL t).trans (Cardinal.mk_le_of_injective (g.onVertex t).injective)
  let e : PointedSystemEmb PX PY :=
    { onVertex := i
      onVertex_strong := fun t =>
        K.coherence (i t) (f.onVertex t) (g.onVertex t) (f.onVertex_strong t)
          (g.onVertex_strong t) (hgi t)
      comm := hi
      pointed := hic }
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    obtain ⟨R0, Q0, hR0, hQ0, h0⟩ := g.extends_witness
    have h1 := PointedSystemMap.preservesRelIndep K D hD hls0 hXL hZL f t F hFfin hF
    refine PointedSystemEmb.indepOver_reflect hD hls0 hYL hZL g.toEmb hR0 hQ0 h0 t _ ?_
    rw [Set.image_image]
    have heq : (fun x => g.toEmb.onVertex t (e.onVertex t x)) = f.toEmb.onVertex t :=
      funext fun x => DFunLike.congr_fun (hgi t) x
    rw [heq]; exact h1
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Y PX PY hXL hYL e hpres
    X.piece PX.piece_witnessing
  let h : PointedSystemMap PX PY :=
    { onVertex := i
      onVertex_strong := e.onVertex_strong
      comm := hi
      pointed := hic
      extends_witness := ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨h, fun t => rfl⟩

end
end AEC
