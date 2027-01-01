/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Choir.Listening
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Finale
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Radiator
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.HarpRich
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Solver

/-! # The concert flare -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA
open Tunnel
open Igneous.Freeze

/-- Activation from the indicated data, in particular the printer. -/
theorem concert_flare (z : Archive) [z.Ukulele]
    [z.Printer] [z.PrinterOK] [z.Weld] [z.Lacquer]
    (cleans : z.ClearHarp z.seed)
    (forte : z.Forte)
    (screen : z.Gobo (actorTag z.E) z.seed)
    (visible : ∀ (s : Slot) (l : Low s) (x : z.Cast), z.Visible l (z.Zdrop (z.enact x))) :
    Nonempty (Flare z) := by
  have := z.richHarp
  have : z.Airtime := {
    emission := z.radiator_proof
    screen := visible _
  }
  obtain ⟨t,s,u⟩ := z.finale cleans
  exact z.listen forte screen t s u

end OAI.NumberTheory.RankCircuits.Archive
