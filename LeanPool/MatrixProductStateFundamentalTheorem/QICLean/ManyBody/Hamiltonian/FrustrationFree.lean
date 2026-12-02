/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Common kernels of interaction terms

The zero space of an interaction is the subspace of vectors annihilated
by all its terms. This is the common kernel used for parent Hamiltonians.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} {T : ι → Finset V}

/-- The zero space of an interaction, the intersection of the kernels of its terms. -/
noncomputable def zeroSpace (Φ : Interaction X T) :
    Submodule ℂ (EuclideanSpace ℂ (Config X)) :=
  ⨅ i, LinearMap.ker (toEuclideanLin (Φ.term i))

/-- A vector belongs to the zero space exactly when every term annihilates it. -/
theorem mem_zeroSpace_iff {Φ : Interaction X T} {ψ : EuclideanSpace ℂ (Config X)} :
    ψ ∈ Φ.zeroSpace ↔ ∀ i, Φ.term i *ᵥ WithLp.ofLp ψ = 0 := by
  simp [zeroSpace, Submodule.mem_iInf, LinearMap.mem_ker, toLpLin_apply]

end ManyBody.Interaction
