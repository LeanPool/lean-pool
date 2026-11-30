/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.Branching.Branching

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Continuity of the Schur matrix in its argument. -/

@[expose] public section

namespace GRH

/-- Over a topological commutative ring R, the map sending a tuple g of square matrices to its
Schur matrix S_κ(g) is continuous. -/
@[fun_prop] lemma continuous_schur {Φ n κ R} [Fintype Φ] [∀ τ, Fintype (n τ)] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : Continuous (@schur Φ R _ _ n n _ _ κ) := by
  have polynomial :
      Continuous fun g : (τ : Φ) → Matrix (n τ) (n τ) R ↦
        (schur κ (PolyRep.genericMatrixAt R n)).map (PolyRep.evalMat g) := by
    apply continuous_matrix
    intro i j
    change Continuous fun g : (τ : Φ) → Matrix (n τ) (n τ) R ↦
      PolyRep.evalMat g ((schur κ (PolyRep.genericMatrixAt R n)) i j)
    simp only [PolyRep.evalMat, MvPolynomial.eval_eq]
    fun_prop
  refine polynomial.congr fun g ↦ ?_
  have specialized : (fun τ ↦ (PolyRep.genericMatrixAt R n τ).map (PolyRep.evalMat g)) = g :=
    funext (PolyRep.genericMatrixAt_map_evalMat g)
  exact (schur_map .refl ..).symm.trans (congrArg (schur κ) specialized)

end GRH
