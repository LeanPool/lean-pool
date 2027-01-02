/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Node
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Fee.Studio

/-! # The radiator property -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo Hearth Tunnel
variable (z : Archive) [z.Ukulele]
variable [z.Printer]

/-- Sparse emission along activated gates:
to arbitrary nonzero precision through g, a sparse band is tight,
both at the gate (sparse loss not much higher than dense loss there)
and against arbitrary perturbations (sparse optimum not much lower than dense).
-/
def Radiator : Prop :=
  ∀ ⦃p d w X Y⦄, z.Charged p d w X Y → ∀ ε : gS.R, 0 < ε →
  ∃ b, Sparse b ∧
    z.harp.band (topAudible b) (d.score z.E) Y ≤ z.harp.cost d Y + topS.res ε.val ∧
    (z.harp.cost d).optimum w X ≤
      (z.harp.band (topAudible b) (d.score z.E)).optimum w X + topS.res ε.val

end OAI.NumberTheory.RankCircuits.Archive
