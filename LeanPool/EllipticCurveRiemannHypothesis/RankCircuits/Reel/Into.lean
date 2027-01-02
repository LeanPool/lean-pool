/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: identification. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Iso
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Deck

/-! # Legality and embedding of the into map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous

open NSA Growth

open HX

variable (z : Archive)

/-- Here the arenas at Sharp and High simply differ in observation scale;
after adjusting that scale, the identification is definitional. -/
def into : z.Zg.Pt → z.High.Pt := fun x => x

@[legal] theorem legal_into : Legal z.into := by unfold into; legal

theorem embeds_into : Arena.Embeds z.into :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ => rfl⟩

end OAI.NumberTheory.RankCircuits.Archive
