/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Wealth
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Covered
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Flag

/-!
# Compactness of subspaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

/-- Optimizer property for rich penalties on subspaces.

OAI.NumberTheory.EllipticRank: no compact cover assumption as in the seed.
This class is just a wrapper around FullStock. Keeping the
Compact interface for downstream elaboration (including to
avoid widespread term & instance search changes). -/
class Compact {G : Scale} {kx : Sig G} (C : HX G kx) : Prop extends C.FullStock where

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj}

theorem detectable_sub (X : I → C.Obj) (hX : Legal X := by legal) :
    Detectable G (fun i => (X i).Sub) := by
  refine ⟨fun _ U V => U.leak V + V.leak U, by legal, fun i U V => ?_⟩
  rw [add_eq_zero_iff_of_nonneg (U.leak_nonneg V) (V.leak_nonneg U)]
  rw [Obj.Sub.leak_eq_zero, Obj.Sub.leak_eq_zero]
  exact le_antisymm_iff.symm

end OAI.NumberTheory.RankCircuits.HX
