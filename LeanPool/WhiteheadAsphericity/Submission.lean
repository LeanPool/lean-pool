/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Topology CyclicTowers.Topology WhiteheadDirect

public theorem problem_nullhomotopic_of_subcomplex_of_contractible.{u} :
    ∀ {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
      [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)] [ContractibleSpace E]
      (_ : DimLETwo (Set.univ : Set E)) (S : CWComplex.Subcomplex (Set.univ : Set E))
      (_ : DimLETwo (Set.univ : Set X)) [CWComplex.Finite (Set.univ : Set X)]
      [ConnectedSpace X] (x : X)
      (_ : Subsingleton (RationalAbelianization (FundamentalGroup X x)))
      (f : C(X, (S : Set E))), f.Nullhomotopic :=
  WhiteheadDirect.nullhomotopic_of_subcomplex_of_contractible

public theorem problem_corollaryB.{u} :
    ∀ {L : Type u} [TopologicalSpace L] [T2Space L]
      [CWComplex (Set.univ : Set L)] [ContractibleSpace L]
      (_ : DimLETwo (Set.univ : Set L)) (K : CWComplex.Subcomplex (Set.univ : Set L)),
      Aspherical (K : Set L) ∧
        ∀ x : (K : Set L), LocallyIndicable (FundamentalGroup (K : Set L) x) :=
  WhiteheadDirect.corollaryB

public theorem problem_whitehead.{u} :
    ∀ {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
      (_ : DimLETwo (Set.univ : Set L)) (_ : Aspherical L)
      (K : CWComplex.Subcomplex (Set.univ : Set L)),
      Aspherical (K : Set L) ∧ ∀ x : (K : Set L),
        LocallyIndicable (FundamentalGroup.map (incl (K : Set L)) x).ker :=
  WhiteheadDirect.whitehead
