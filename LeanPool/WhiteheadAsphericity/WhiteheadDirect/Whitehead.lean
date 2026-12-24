/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Main
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.IdentityBridge

/-!
# Whitehead's conclusion and local indicability

The ambient complex may be infinite and disconnected. The only hypotheses
are on the given spaces. Neither a system theorem nor a geometric rule
is an argument of the results in this file.
-/
@[expose] public section

open Topology CyclicTowers.Topology
open scoped Topology.Homotopy
namespace WhiteheadDirect
universe u

theorem directTheorem : DirectTheorem.{u} :=
  direct_of_coefficients_only coefficients

/-- Theorem A. Vanishing first rational homology is expressed via rational abelianization. -/
theorem nullhomotopic_of_subcomplex_of_contractible
    {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)] [ContractibleSpace E]
    (hd : DimLETwo (Set.univ : Set E)) (S : CWComplex.Subcomplex (Set.univ : Set E))
    (dx : DimLETwo (Set.univ : Set X)) [CWComplex.Finite (Set.univ : Set X)]
    [ConnectedSpace X] (x : X)
    (h₁ : Subsingleton (RationalAbelianization (FundamentalGroup X x)))
    (f : C(X, (S : Set E))) : f.Nullhomotopic :=
  (directTheorem.subcomplex hd S).univ dx x (no_epi_of_rational h₁) f

alias theoremA := nullhomotopic_of_subcomplex_of_contractible

/-- Corollary B. The conclusion holds at each base point. -/
theorem corollaryB {L : Type u} [TopologicalSpace L] [T2Space L]
    [CWComplex (Set.univ : Set L)] [ContractibleSpace L]
    (hd : DimLETwo (Set.univ : Set L)) (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) ∧ ∀ x : (K : Set L), LocallyIndicable (FundamentalGroup (K : Set L) x) :=
  ⟨(directTheorem.subcomplex hd K).aspherical, (directTheorem.subcomplex hd K).locally_indicable⟩

/-- Corollary C. Whitehead's implication and the kernel statement together. -/
theorem whitehead {L : Type u}
    [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : Aspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    Aspherical (K : Set L) ∧ ∀ x : (K : Set L),
      LocallyIndicable (FundamentalGroup.map (incl (K : Set L)) x).ker :=
  directTheorem.conclusions hd hL K

alias corollaryC := whitehead

/-- The Whitehead implication for a general aspherical ambient complex. -/
theorem aspherical_subcomplex
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : Aspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) : Aspherical (K : Set L) :=
  (whitehead hd hL K).1

/-- In particular, with the actual cubical second homotopy group of mathlib. -/
theorem piTwo_subcomplex
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : Aspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) (x : (K : Set L)) :
    Subsingleton (π_ 2 (K : Set L) x) :=
  aspherical_subcomplex hd hL K x 0

end WhiteheadDirect
