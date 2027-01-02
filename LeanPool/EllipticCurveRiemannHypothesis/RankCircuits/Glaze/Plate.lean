/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: station.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Glaze.Spiral
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Deck

/-! # Scopes and focusing on plates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Glaze
variable (z : Archive)

/-- The scope of the main object with width taken from the high slot. -/
abbrev scope : z.main.Scope := ⟨hiSlot.mu, by trop⟩

/-- Real High matrix syntax. -/
abbrev realGrid := z.main.realGrid

/-- A real grid `M` is focused when it is focused for the scope of `z`. -/
abbrev Focused (M : z.realGrid) := z.scope.Focused M

@[legal] lemma legal_focused : Legal z.Focused := z.scope.focused_legal

/-- Arch real action. -/
def projector (M : z.realGrid) : z.High.carrier.End := z.scope.project M

@[legal] lemma legal_projector : Legal z.projector := z.scope.project_legal

example {I : NSA.Obj.{0}} (key : z.main.coords → I) (x : z.High.Pt) : Prop :=
  ∀ A : z.realGrid, z.Focused A → (∀ i j, key i ≠ key j → A i j = 0) →
    x.leak (z.projector A) x = 0

end OAI.NumberTheory.RankCircuits.Archive
