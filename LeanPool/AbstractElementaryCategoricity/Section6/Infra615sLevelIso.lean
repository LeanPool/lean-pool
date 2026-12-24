/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.General615

/-!
- result: Proposition 6.15 (presentation-invariant form), arbitrary working scheme
- step: the value `F(J)` of a natural presentation at an order `J` of eligible size `μ` is
  vertexwise `K`-isomorphic, through a structural isomorphism, to any given object at level `μ`
- excerpt: aec.tex 3345 "Proposition 6.15, in its presentation-invariant form, puts Y over X into
  L = F(J + W)"; Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered
  presentation" with the empty-diagram clause (all objects at a level are isomorphic).
- note: interpretation (not a repair): the shared form of the route used in
  `infra_83_samples_high_general` ("Y ≃ F(Z)") and `infra_67s_chart_suborder` ("In a chart for the
  large object"): `W.diagram_iso` on the empty list gives a structural isomorphism, whose vertex
  maps are bijective embeddings, hence `K`-isomorphisms.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **`F(J)` is isomorphic to every object at its level (`infra_615s_level_iso`).** -/
theorem infra_615s_level_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} (G : General.NaturalPresentation W fs Adm)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J]
    [Fact (Adm J)] (hJ : #J = μ) (Y : W.Object μ hμ) :
    ∃ (φ : SystemArrow K S (W.asSystem hμ (G.pres hμ J hJ)) (W.asSystem hμ Y))
      (_ : W.IsStructIso (X := G.pres hμ J hJ) (Y := Y) φ)
      (e : ∀ v, ((W.template.present J).obj v).carrier ≃[K.τ] ((W.asSystem hμ Y).obj v).carrier),
      ∀ v x, e v x = φ.onVertex v (G.e hμ J hJ v x) := by
  have h0 : #PEmpty.{u + 1} < μ := by
    rw [mk_eq_zero]; exact aleph0_pos.trans_le (W.eligible_infinite μ hμ)
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso (G.pres hμ J hJ) Y _ _ h0).1 (W.diagram_empty _ _)
  exact ⟨φ, hφ, fun v => (⟨Equiv.ofBijective _ (W.isStructIso_bijective _ _ φ hφ v),
    (φ.onVertex v).map_fun', (φ.onVertex v).map_rel'⟩ : _ ≃[K.τ] _).comp (G.e hμ J hJ v),
    fun v x => rfl⟩

end
end AEC
