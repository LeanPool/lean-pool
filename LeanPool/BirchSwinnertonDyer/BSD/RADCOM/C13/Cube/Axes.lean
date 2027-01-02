/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Coordinates
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Const

/-!
# Axes and parameters for joint cubes

A tail corresponds to fixed lower bounds `ta tw` on marker widths:
vertical and horizontal, respectively.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube
open Mix Translation Cones

variable {n d : ℕ} (p : Fin d → Post n)

/-- The set of horizontal marker indices of the posts. -/
abbrev zs := (frames p).mark

/-- The frame consisting of the horizontal markers with no other slots. -/
abbrev zFrame : Frame n := ⟨zs p, ∅⟩

/-- The frame consisting of the posts' slots with no markers. -/
abbrev refFrame : Frame n := ⟨∅, (frames p).slots⟩

/-- The diagonal width on the vertical markers with entries `a`. -/
abbrev yWidth (a : Fin d → ℚ) := diagWidth y a
/-- The diagonal width on the horizontal markers with entries `w`. -/
abbrev zWidth (w : Fin d → ℚ) := diagWidth (marks p).Z w

/-- Marker-only tail. -/
abbrev tail (ta tw : ℚ) :=
  mixedDom (marks p).markers ∅ ((marks p).tail ta tw)

/-- The pairing of the markers, at given offset. -/
abbrev offset {Λ : Type*} [Add Λ] (τ : ℕ → Λ) :=
  Pairing.offset (Y d) (mate p) τ

/-- Cone parameters for use throughout a tail.
We keep a quarter-cap bound, when some steps would only need full cap. -/
structure Safe (B : Box) (ta tw : ℚ) (e L : ℝ) : Prop where
  ta_pos : 0 < ta
  tw_pos : 0 < tw
  slope : B.nuHi ≤ L
  pos : 0 < e
  small : 4*e < cap ta tw B.lo

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
