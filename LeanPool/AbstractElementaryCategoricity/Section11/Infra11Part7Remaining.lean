/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Objects

/-!
# Proposition 11.7

Objects come from the tiled presentations and categoricity. Arrows are the pointed geometric
arrows of Definition 11.1.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_7_assemble`. -/
theorem infra_11_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
        G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
          φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
          ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
        ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) := by
  exact infra_11_7_objects K D hD hD0 hls0 hL E T hT hcat

end
end AEC
