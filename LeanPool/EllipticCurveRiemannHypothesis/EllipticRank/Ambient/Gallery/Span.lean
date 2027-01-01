/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Cable
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.Reservations
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Showpiece
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Basin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Axis spans and plates of a run -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) [z.toPlayhouse.OffBook]

/-- Axis (raw section zone; will have good properties through master width).
Image along the first input spool of a cube cable. -/
def axis (x : ℝˢ) : z.C.Zone z.String :=
  (z.cable (z.cubeKey x)).image z.pull

@[legal] theorem legal_axis : Legal z.axis := by unfold axis; legal

/-- The liner on `z.base` whose function sends `x` to `z.axis (min z.bar (max 0 x))`, with trivial
denominator. -/
abbrev liner : Liner true z.base where
  v x := z.axis (min z.bar (max 0 x))
  legal_v := by legal
  den := ⊥
  le _ := bot_le

/-- The sheets `⟨z.base, z.liner⟩`. -/
abbrev sheets : Sheets true := ⟨z.base,z.liner⟩

lemma axis_strip {x} (h : z.cfg.Strip x) : z.sheets.v x = z.axis x := by
  change z.axis (min z.bar (max 0 x)) = _
  rw [max_eq_right h.1,min_eq_right (show x ≤ z.bar from h.2)]

lemma axis_width {x} (h : z.cfg.Width x) : z.sheets.v x = z.axis x :=
  z.axis_strip h.strip

/-- Facts about sections as zones. -/
class Starry : Prop where
  dims {x} : z.Size x → (z.axis x).dim = z.base.unit * z.G.res x
  widen {x y} : z.Size x → z.Size y → x ≤ₐ[z.G.v] y → z.axis x ≤ z.axis y
  sheath {k} {f : Advert z.toPlayhouse} :
    f.Fit → f.Print k → ∀ a, (z.cable k).image (z.spool a) ≤ z.axis (f.width a)

export Starry (dims widen sheath)

/-- The plates `⟨z.sheets, p⟩` formed from the sheets and the printing `p`. -/
abbrev plates (p : Printing z.sheets) : Plates true := ⟨z.sheets,p⟩

/-- Sections target (see Ambient/Sections). -/
def Span :=
  z.Starry ∧
  (∃ a : ScopeLaw (t := z.sheets) z.motor, Canopy a.action StageSize.rolls) ∧
  ∃ p : Printing z.sheets, SectionPage (z.plates p)

end Run

end OAI.NumberTheory.EllipticRank.Casting
