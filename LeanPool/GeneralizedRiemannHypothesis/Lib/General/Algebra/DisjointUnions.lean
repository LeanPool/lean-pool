/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.CechDescent

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `H.sigma_bijective` adapts
-- `CategoryTheory.Functor.mapExt_bijective_of_preservesInjectiveObjects`,
-- `CategoryTheory.hasExt_of_enoughInjectives` from
-- `Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughInjectives.lean`,
-- `Mathlib/Algebra/Homology/DerivedCategory/Ext/MapBijective.lean`.

/-! General lemmas of commutative and general algebra (textbook or folklore). -/

@[expose] public section

namespace GRH

open CategoryTheory Abelian.Ext Function Comparison LongExactSeq ShortComplex

/-- Cohomology turns disjoint unions into products: the map H^n(∐ X_i, F) → ∏ H^n(X_i, F) given
by pull-back along the inclusions is bijective. -/
lemma H.sigma_bijective {C} [Category C] {ι} X F n :
    Bijective fun x i ↦ map F (freeAb.map (@sigma.ι C _ ι X i)) n x := by
  induction n generalizing F
  · have e Y := (homEquiv₀.trans (freeAb.homEquiv Y F)).symm.bijective
    exact (bijective_iff_of_comm_sq (by simp +instances [funext_iff, Adjunction.homEquiv, map,
      freeAb]) (e _) (.piMap (e ∘' X))).1 (Equiv.mk (swap (sigma.ι X · ≫ ·)) sigma.desc).bijective
  · simp only [← id_pull] at *
    apply Hom.bijective_succ_family fun _ ↦ pull_hom_covariant (φ := 𝟭 C)
      ⟨exact_cokernel (Injective.ι F)⟩ ⟨exact_cokernel _⟩ (𝟙 _) _ <;>
      solve_by_elim [(exact_delta_f ..).1, eq_zero_of_injective]

end GRH
