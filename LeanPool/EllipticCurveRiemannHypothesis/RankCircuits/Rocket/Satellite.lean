/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: sparse printer, upper interface only.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Seed
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Lift
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.ViewLeak
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sample
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Hearth.Score
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.NormalResidue
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Mac.Swing
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Mac.Base

/-! # Satellite constructions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
variable (z : Archive) [z.Printer]

open Hearth Tunnel Ramp Harp

/-- Arch trial hypothesis for a printer. `gala` can differ
from the default drop; it has to agree there on `z.seed` and give
the required leakage identities on the satellite (while movement
bounds before dropping can already use `topS`). -/
class Lacquer where
  /-- The point of `z.Z` assigned to each fuel as its satellite. -/
  satellite : Fuel → z.Z.Pt
  /-- The drop at `z.High` assigned to each point of `z.Z`. -/
  gala : z.Z.Drop z.High
  stats_seed : z.seed.Fits gS ∧ gala z.seed = z.Zdrop z.seed
  satFits (f) : (satellite f).Fits gS
  sat_leak {f : Fuel} (ok : f.OK) :
    (f.mock z.E).Uses (fun i =>
      (gala (satellite f)).leak
        (z.main.ver hiSlot (z.mainLift (noteMat i))) (gala (satellite f)) = 0)
  sat_cost {f : Fuel} (ok : f.OK) :
    (satellite f).d z.seed ^ 2 ≤ topS.res (f.debit z.E + U^1600)

  sat_d {f g : Fuel} (sg : f.Swing g) :
    (satellite f).d (satellite g) ≤
      topS.res (f.sigma g) + topS.res (f.sigma g/U^60 + U^530)
  sat_tail {f g : Fuel} (sg : f.Swing g) (t) :
    (satellite f).tail (satellite g) t ≤
      Normal.rtail (topS.res (f.sigma g)) t + topS.res (f.sigma g/U^60 + U^530)

export Lacquer (satellite gala stats_seed satFits sat_leak sat_cost sat_d sat_tail)

example [z.Lacquer] (f) : (z.satellite f).Fits gS := z.satFits f

end OAI.NumberTheory.RankCircuits.Archive
