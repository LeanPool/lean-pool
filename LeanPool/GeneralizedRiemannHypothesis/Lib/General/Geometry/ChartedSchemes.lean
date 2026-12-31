/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.ProperAtlas
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Descent.AlmostAcyclic

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

This file: Bijectivity of a comparison defines a closed class; charted schemes (`IsCharted`). -/

@[expose] public section

namespace GRH

open CategoryTheory Functor AlgebraicGeometry


variable {C C' D} [Category C] [Category C'] [Category D] {F F'} (c : Comparison F F') {ψ : C ⥤ D}
  {ψ' : C' ⥤ D} (η : ψ' ⟶ c.φ ⋙ ψ)

/-- Given a comparison c from F to F' along φ, functors ψ, ψ' to D and η: ψ' → ψ∘φ, the property
of N on D that c along N(η) is bijective in every degree holds for 0 and passes along short
exact sequences (`IsClosedClass`). -/
lemma Comparison.isClosedClass : IsClosedClass fun N ↦ c.IsBijective (N :=
  ψ ⋙ N) (whiskerRight η N) :=
      (c.devissage ((whiskeringLeft ..) ψ) ((whiskeringLeft ..).map η)).isClosedClass

/-- For η: ψ' → ψ∘φ and a set-valued functor P on D, the comparison H^n(P∘ψ, F) → H^n(P∘ψ', F')
induced by c and η is bijective for every n. -/
abbrev Comparison.IsBijectiveOn P := c.IsBijective (freeAbMap (Y := ψ ⋙ P) (whiskerRight η P))

/-- Y is charted over the R-algebra k: some subfunctor of the functor of points of Y on
k-algebras satisfies `IsCharting`. -/
class IsCharted {R} (Y : Over (Spec R)) k [CommRing k] [Algebra R k] where
  exists_isCharting : ∃ V, @IsCharting k _ (algPointsOf k R Y) V

end GRH
