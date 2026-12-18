/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Orbit
public import LeanPool.OrdinaryChowla.LocalLift.Branches
public import LeanPool.OrdinaryChowla.Vertical.Mean

/-! # The quotient branch of the local lift induction -/

@[expose] public section
noncomputable section
namespace Chowla.LocalLift.Orbit
open OAI.Erdos3.CircleFourier
open Vertical
open Transport (Action)

variable {G J : Type*} {X : Type*} [PseudoMetricSpace X] [Group G] [Group J]

/-- The local score is controlled by the score of the averaged observable up to `ε`. -/
def averaged (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (A : IsometricCircleAction X) (ε : ℝ) : (D.problem L g N Q).Case :=
  fun _p b F h => along N b F h ≤ along N b (family A F) h + ε

end Chowla.LocalLift.Orbit
