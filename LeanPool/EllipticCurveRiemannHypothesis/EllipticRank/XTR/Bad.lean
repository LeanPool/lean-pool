/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Sub

/-! # Apart and bad pairs of flags -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Vanishing says complementary. -/
def apart (a a' : V.Sub) :=
  (a ⊓ a').dim + (V.dim - (a ⊔ a').dim)

/-- Vanishing says both pairs complementary; a splits along b;
and a ∧ b ≤ c. -/
def bad (a a' b b' c : V.Sub) :=
  apart a a' + apart b b' + (V.dim - (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)).dim)

@[legal] theorem legal_apart : Legal (@apart G κ C) := by unfold apart; legal
@[legal] theorem legal_bad : Legal (@bad G κ C) := by unfold bad; legal

end OAI.NumberTheory.RankCircuits.XTR
