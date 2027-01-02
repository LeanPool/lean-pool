/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Broad
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Contract

/-! # Rich casts of broad scripts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gate

open Inv.Palette

private def refl {g : Gems.Grid} (a : Gems.Shape g) : a.Iso a := LinearEquiv.refl _ _

/-- With a broad script, get Richness from the cast. -/
theorem Cast.rich {t : Script} (b : t.Broad) {r : Shard} (x : Cast t r) (m : x.Meets) :
    Rich (x.extra m) t.Eligible := by
  apply Script.rich t b
  intro j
  refine ⟨x.score j, .win j, refl (t.demand j).src, Cast.Accept.award _, ?_⟩
  intro _ p hp
  rw [sub_eq_add_neg _ ((x.palette m).cost _), add_comm _ (-_), ← add_sub_assoc]
  exact hp.1.winner j

end OAI.NumberTheory.EllipticRank.Gate
