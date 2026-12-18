/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4ExtendOfPreserves
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledMoveGeom

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: clause (2), induced arrows.
- excerpt: 4397 '2. Order embeddings of the corresponding tiles and buffers, fixing the initial
  pointed data, induce arrows, including between different eligible levels.'; 4418 'Next consider
  componentwise order embeddings into enlarged tiles and buffers ... This contradicts independence
  of a over D_s(X). Lemma 11.4 therefore gives an arrow. The proof did not require equal source and
  target sizes.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in
  `Proposition116Clauses.lean`, not a repair. Proof: the induced embedding `tiledEmb`
  (`TiledInduced.lean`) preserves relative independence (`tiledEmb_preservesRelIndep`,
  `TiledMoveGeom.lean`: the finite dependence witness is moved into the old tiles by
  `exists_zdata`, `TiledMove.lean`), so Lemma 11.4 makes it an arrow. The standing hypothesis `ls K
  ≤ D.lam0` is used by Lemma 11.4.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- Proposition 11.6(2). -/
theorem infra_11_6_arrows (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (_hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν →
      Prop116Arrows T n L μ ν := by
  intro T
  refine ⟨D.lam0, fun μ ν _ hμ _ _ σ d d' hd hd' X Y PX PY pX pY e => ?_⟩
  have large : ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.LargeVertices D := by
    intro Z PZ t
    have := Cardinal.mk_le_of_injective (PZ.copy t).injective
    rw [← D.card_eq]
    exact this
  have hX := large X PX
  have hY := large Y PY
  have hpres := tiledEmb_preservesRelIndep hD hls0 hd hμ pX pY e hX hY
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Y PX PY hX hY
    (tiledEmb pX pY e) hpres X.piece PX.piece_witnessing
  exact ⟨⟨(tiledEmb pX pY e).onVertex, (tiledEmb pX pY e).onVertex_strong,
    (tiledEmb pX pY e).comm, (tiledEmb pX pY e).pointed,
    ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩⟩,
    fun s x => iso_tiledMap pX pY e s x⟩

end
end AEC
