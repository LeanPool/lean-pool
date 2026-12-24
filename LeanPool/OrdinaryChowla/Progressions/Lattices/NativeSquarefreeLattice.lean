/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Sampling.NativeSquarefreeGrids

/-! # Native Squarefree Lattice -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

/-- Closure of the squarefree coordinate grid under the BCH product. -/
def SquarefreeGridStable (p : ℝ) (B : ℕ) : Prop :=
  ∀ x ∈ coordinateGridModule (M.squarefreeBasis p) B,
    ∀ y ∈ coordinateGridModule (M.squarefreeBasis p) B,
      lieBCH (Fintype.card (ReplicatedIndex bound)) x y ∈ coordinateGridModule
        (M.squarefreeBasis p) B

/-- BCH subgroup formed by the stable grid in the squarefree basis. -/
noncomputable def squarefreeLattice (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B) :
    Subgroup (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound =>
      j.1)).Group :=
  coordinateGridBCHSubgroup (M.squarefreeBasis p) B
    (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound =>
      j.1)).lowerCentralSeries_eq_bot
    hstable

theorem squarefreeLattice_coordinates (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B) :
    bchSubgroupCoordinates (M.squarefreeBasis p) (M.squarefreeLattice p B hstable) =
      scaledIntegerGrid B :=
  coordinateGridBCHSubgroup_coordinates _ _ _ hstable

theorem squarefreeLattice_permute (p : ℝ) (B : ℕ) (hstable : M.SquarefreeGridStable p B)
    (e : Equiv.Perm (ReplicatedIndex bound)) (he : ∀ j, (e j).1 = j.1)
    (g : (M.filtration.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).Group) :
    NilpotentLieBCHGroup.map
        (M.filtration.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1) e he).toLieHom g
          ∈
        M.squarefreeLattice p B hstable ↔ g ∈ M.squarefreeLattice p B hstable :=
  M.squarefreeGrid_permute_iff p e he B g.coord

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
