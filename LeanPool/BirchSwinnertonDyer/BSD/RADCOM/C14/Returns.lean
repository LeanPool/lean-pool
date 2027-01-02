/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Packet

/-!
# Returns and admissibility

The predicates linking simultaneous returns, propagation and comparison.
Prices and widths are in **physical** units (not normalized by width).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Horizontal bundle at center c and rational width w. -/
abbrev host (c : ℚ) (p : Post a) (w : ℚ) := M.obj p.fr (w • p.ray c)

/-- Origin packet at absolute depth r. -/
abbrev origin (c : ℚ) (p : Post a) (w : ℚ) (r : ℝ) :=
  M.bpacket p.fr (w • p.ray c) p.z 0 r

/-- Gap to origin packet, in units of length at the place. -/
abbrev breach (v : W.Place) (c : ℚ) (p : Post a) (w : ℚ) (h r : ℝ)
    (U : W.G.Back.Cut) : ℝ :=
  W.bmass.gap (v.bar h (M.host c p w) U)
    (v.bar h (M.host c p w) (M.origin c p w r))

/-- The constant `1 / 10^300`. -/
def returnPrecision : ℝ := 1 / 10^300

lemma returnPrecision_pos : 0 < returnPrecision := by unfold returnPrecision; positivity

/-- A return: a regular nonbottom cut `U` of the host at width `w` with cost and breach of order
`returnPrecision * R * w`. -/
structure Return (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) (w : ℚ)
    (U : W.G.Back.Cut) : Prop extends W.Regular (M.host c p w) U where
  pos : 0 < w
  ne_bot : U ≠ ⊥
  cost : W.cost (M.host c p w) U ≤ returnPrecision * (R * w) * len U
  gap : M.breach v c p w (R*w) (returnPrecision*w) U ≤
    returnPrecision * (R * w * len U)

/-- A return exists at the place `v` for the rate `R`, shift `c` and post `p`: some width `w` and
cut `U` form a `Return`. -/
def Returns (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) : Prop :=
  ∃ w U, M.Return v R c p w U

/-- Admissible for the comparison. -/
structure Admissible (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) (w : ℚ)
    (U : W.G.Back.Cut) : Prop extends W.Regular (M.host c p w) U where
  pos : 0 < w
  rank : 1 / 10^41 * W.r (M.host c p w) ≤ len U
  cost : W.cost (M.host c p w) U ≤ 1 / 10^40 * (R * w) * len U
  gap : M.breach v c p w (1 / 10^13 * R * w) (1 / 10^8 * (w : ℝ)) U ≤
    1 / 10^27 * (1 / 10^13 * R * w * len U)

end OAI.NumberTheory.BSD.RADCOM.Mix
