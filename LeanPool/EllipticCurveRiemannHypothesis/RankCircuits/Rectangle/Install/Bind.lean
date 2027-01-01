/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Install.Digits
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Install.Flight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Install.Masks
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Install.Polish
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Install.Trays
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Regatta
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Installing the pages structure and regatta -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable (z : Boat) [Fair z]

theorem fitted : Pages z.press where
  toSectionPage := z.hoist_sections _
  toColdPage := z.hoist_cold _
  toFlightPage := z.flights
  toHotPage := z.heat
  toTrayPage := z.trays
  toEdgePage := z.edges
  toMaskPage := z.masks
  toDigitPage := z.digits
  toLensPage := z.lenses

end Boat

theorem regatta : Regatta := by
  intro z fair
  exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩

end OAI.NumberTheory.RankCircuits.Square
