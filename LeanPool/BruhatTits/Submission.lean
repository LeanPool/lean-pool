/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BruhatTits.Graph.Tree
public import LeanPool.BruhatTits.Harmonic.Application
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_BTtree.{u_1} :
    ∀ {K : Type u_1} [Field K] {R : Subring K} [IsDiscreteValuationRing.{u_1} ↥R]
      [IsFractionRing (↥R) K],
      SimpleGraph.IsTree.{u_1} (V := BruhatTits.Vertices R) BruhatTits.BTgraph :=
  _root_.BruhatTits.BTtree

public theorem problem_BTlaplace_surjective.{u_1, u_2, u_3} :
    ∀ {K : Type u_1} [Field K] (R : Subring K) [IsDiscreteValuationRing.{u_1} ↥R]
      [IsFractionRing (↥R) K] [Finite.{u_1 + 1} (IsLocalRing.ResidueField ↥R)]
      (A : Type u_2) (M : Type u_3) [CommRing A] [AddCommGroup M]
      [Module A M],
      Function.Surjective (α := (↑(SimpleGraph.edgeSet BruhatTits.BTgraph) : Type u_1) → M) (β :=
        BruhatTits.Vertices R → M)
        (⇑(BruhatTits.BTlaplace R A M) :
          ((↑BruhatTits.BTgraph.edgeSet : Type u_1) → M) → BruhatTits.Vertices R → M) :=
  _root_.BruhatTits.BTlaplace_surjective
