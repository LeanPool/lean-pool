/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Carillon.Tap
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Choir.Ignition
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Dance
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Lap
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Jamb.Latch
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bourse.Trade
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Injector
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Clink
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Concert
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Driver
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Turntable
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bell.Vibration
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Keelson.Luff
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Solver

/-! # Listening step of the final argument -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA
open Tunnel
open Igneous.Freeze

variable (z : Archive) [z.Ukulele] [z.RichHarp] [z.Printer] [z.Airtime] [z.Weld] [z.Lacquer]

/-- Delivery from activation hypotheses. -/
theorem listen
    (forte : z.Forte)
    (screen : z.Gobo (actorTag z.E) z.seed)
    (t : z.harp.Tuned z.motionPlay z.seed)
    (s : z.harp.HasStrike z.seed z.motionPlay)
    (u : z.harp.ToStrike z.seed z.motionPlay) :
    Nonempty (Flare z) := by
  obtain ⟨f,p⟩ := forte
  have b := Harp.Instrument.Carillon.mk t p z.depot
  have c : z.harp.ClearTone z.seed := b.clearTone s
  have l := z.listener b c u
  have aero : z.Aero := ⟨z.seed_engine z.trade z.injector, z.ascent_of_opaque z.opaque_of_mask⟩
  have pursuit : z.Pursuit := z.pursuit_of_warm (z.seed_warm z.trade z.injector)
  have sky : z.Sky f := ⟨aero, b.unison⟩
  obtain ⟨a,q⟩ := sky.aero.anchor
  exact deliver pursuit q ⟨c,z.clinks,q.readyPair l⟩
    (fun {R} v => HighSeas.geometry R v sky q (q.flat l v.has (by trop [v.time])))
    (MW.Breeze.turntable z) screen

end OAI.NumberTheory.RankCircuits.Archive
