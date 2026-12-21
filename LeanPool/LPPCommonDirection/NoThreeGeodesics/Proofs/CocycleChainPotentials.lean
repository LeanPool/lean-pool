/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PhiPotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PsiPotential
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PotentialAlgebra
import Mathlib.Tactic

/-!
# Potentials along finite chains of cocycles

A finite ordered chain defines adjacent potential differences and potential differences from its
terminal cocycle. Their increments are differences of cocycle increments. This supports the
proof of Proposition 6.3 of *Geodesics with a common direction in the planar corner growth
model*.

These potentials are defined after `eq:chain` and used to prove `eq:count-face`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- The potential difference across one adjacent pair of a finite chain, as defined after
`eq:chain`. -/
def chainPhi {ω : WeightEnvironment} {m : ℕ}
    (B : Fin (m + 1) → RecoveringCocycle ω) (i : Fin m) : Lattice → ℝ :=
  phiPotential (B i.castSucc).val (B i.succ).val

/-- The potential difference from a chain member to its terminal field, as defined after
`eq:chain`. -/
def chainPsi {ω : WeightEnvironment} {m : ℕ}
    (B : Fin (m + 1) → RecoveringCocycle ω) (i : Fin m) : Lattice → ℝ :=
  psiPotential (B i.castSucc).val (B (Fin.last m)).val

/-- A chain-potential increment is the corresponding difference of field increments,
as used to prove `eq:count-face`. -/
theorem chainPhi_sub_eq_field
    {ω : WeightEnvironment} {m : ℕ}
    (B : Fin (m + 1) → RecoveringCocycle ω) (i : Fin m)
    (x y : Lattice) :
    chainPhi B i y - chainPhi B i x =
      (B i.castSucc).val x y - (B i.succ).val x y := by
  -- The two potential increments subtract to the adjacent field difference.
  exact phiPotential_sub_eq_field (B i.castSucc).val (B i.succ).val
    (B i.castSucc).property.1 (B i.succ).property.1 x y

/-- A terminal chain-potential increment is a difference of field increments,
as used to prove `eq:count-face`. -/
theorem chainPsi_sub_eq_field
    {ω : WeightEnvironment} {m : ℕ}
    (B : Fin (m + 1) → RecoveringCocycle ω) (i : Fin m)
    (x y : Lattice) :
    chainPsi B i y - chainPsi B i x =
      (B i.castSucc).val x y - (B (Fin.last m)).val x y := by
  -- The terminal field stays fixed while the first chain index varies.
  exact psiPotential_sub_eq_field (B i.castSucc).val (B (Fin.last m)).val
    (B i.castSucc).property.1 (B (Fin.last m)).property.1 x y

end LPP.NoThreeGeodesics
