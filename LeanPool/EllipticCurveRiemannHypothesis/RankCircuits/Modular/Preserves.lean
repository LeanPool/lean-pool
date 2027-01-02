/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MNP

/-!
# Modular prices on possibly infinite site sets

`Preserves p` means pulling the price back to any finite set gives
a price respecting modular comparison. This form is convenient for
compactness arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

/-- A price `p` on possibly infinite sites preserves comparison when its pullback along any finite
family respects modular comparison. -/
def Preserves {S : Type} {W : Finset S → ℝ}
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W
        (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) : Prop :=
  ∀ {I : Type} [Finite I] (f : I → S)
    {X Y : Type} [Finite X] [Finite Y] {L : Layout I X} {t : X → ℚ}
    {M : Layout I Y} {u : Y → ℚ},
    Comparison L t M u → p.val (L.map f) t ≤ p.val (M.map f) u

end OAI.NumberTheory.RankCircuits.Modular
