/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Beacon
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Cost
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Flares -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX VF

variable {g : Scale} {z : Archive} {s : Slot}

/-- Slot manifestation of a VF output, at finest precision,
normalized by volume. -/
abbrev display (s : Slot) (o : Output z) : (wharf z s).Pt :=
  (wharf z s).project (o.Y s) (o.Y s).fits_same

@[legal] theorem legal_display : Legal (display (z := z)) := by
  unfold display
  legal

/-- A torch illuminating a VF output family. -/
structure Flare (z : Archive) where
  /-- The torch on `z` illuminating the output family. -/
  torch : Torch z
  /-- The output of `z` attached to each point of the dome. -/
  Y : Dome z.E → Output z
  legal_Y : Legal Y
  dawn {p} : NS p → Dawn (Y p)
  charge {p : Dome z.E} : NS p → p.Diagonal → ∀ {x}, Wide x →
    sectionCost z x ((Y p).K x) ≤ₐ[2] Camp.main.G.res p.charge
  rough {p : Dome z.E} : NS p → ∀ {x}, Wide x →
    sectionCost z x ((Y p).K x) ≤ₐ[2] Camp.main.G.res (2^z.E.r * p.charge)
  shines {s : Slot} : s.Good gS → Beacon torch (fun p => display s (Y p))
  glimmers {s : Slot} : Low s → Remote torch (fun p => display s (Y p))

namespace Flare
attribute [legal] legal_Y

variable (f : Flare z)

/-- Slot family. -/
abbrev pt (s : Slot) (p : Dome z.E) := display s (f.Y p)

@[legal] theorem legal_pt : Legal f.pt := by unfold pt; legal

theorem beacon (hs : s.Good gS) : Beacon f.torch (f.pt s) := f.shines hs

theorem remote (hs : Low s) : Remote f.torch (f.pt s) := f.glimmers hs

end Flare
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
