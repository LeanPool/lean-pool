/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: the fixed pointed template.
- excerpt: 4388 'The order template E gives a presentation in G_L as follows. Choose a fixed
  initial order carrying the whole enumeration of M_0.'; 4406 'using the literal embeddings
  supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the fixed
  enumeration of M_0.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in
  `Proposition116Clauses.lean`, not a repair.
- note: INTERPRETATION (Dec 15): the template is the fixed placement of aec.tex 4015 ("Fix the
  stabilized diagram ∆ of this entire enumeration"), so it carries ∆.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The order template of Theorem 2.6 with a fixed initial order carrying a pointed copy of `M₀`.
At the sufficiently closed level `λ₀` the model `E(J₀)` of the initial order `J₀` of size `λ₀` is
isomorphic to `M₀` (categoricity at `λ₀`), which gives the pointed copy with its diagram `Δ`. -/
theorem infra_11_6_template (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    Nonempty (PointedOrderTemplate D) := by
  have : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
  obtain ⟨E, hmem, -⟩ := theorem_2_6 K
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have hinf : ℵ₀ ≤ D.lam0 := P.aleph0_le hμ
  have hls : ls K < D.lam0 := P.ls_lt hμ
  let J : Type u := lvlOrder D.lam0
  have hJ : #J = D.lam0 := mk_lvlOrder hinf
  have hcard : Model.card (E.obj J) = D.lam0 := by
    apply le_antisymm
    · calc Model.card (E.obj J) ≤ #J + E.ell := E.card_upper
        _ = D.lam0 := by rw [hJ, E.ell_eq]; exact Cardinal.add_eq_left hinf hls.le
    · calc D.lam0 = #J := hJ.symm
        _ ≤ Model.card (E.obj J) := E.card_lower (I := J)
  obtain ⟨iso⟩ := hD0.categorical.unique_model D.M0 (E.obj J) D.inM0 (hmem J) D.card_eq hcard
  have hs : K.Strong iso.toEmbedding := strong_of_equiv K iso D.inM0
  -- INTERPRETATION (Dec 15): the template is the fixed placement of aec.tex 4015, whose large
  -- presentation carries the fixed diagram ∆ by definition.
  have hne : Nonempty D.Placement := ⟨⟨E, J, inferInstance, inferInstance, iso.toEmbedding, hs⟩⟩
  let Pl := Classical.choice hne
  have hPm : K.Mem (Pl.E.obj Pl.J₀) := K.strong_mem_cod _ Pl.copy_strong
  have h := D.Delta_strong D.M0 (Pl.E.obj Pl.J₀) (Language.Embedding.refl K.τ D.M0.carrier)
    Pl.copy D.inM0 hPm Pl.copy_strong D.Delta_base
  exact ⟨{ E := Pl.E
           J₀ := Pl.J₀
           order := Pl.order
           nonempty := Pl.nonempty
           copy := Pl.copy
           copy_strong := Pl.copy_strong
           copy_delta := by simpa using h
           copy_diagram := fun _ => MinimalData.Placement.fixed_hasDiagram hne }⟩

end
end AEC
