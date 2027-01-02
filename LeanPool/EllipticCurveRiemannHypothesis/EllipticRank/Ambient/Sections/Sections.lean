/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.LastSeat
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Sections.SectionSeal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Width clamping and section bounds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

variable [z.toPlayhouse.OffBook]

omit [z.toPlayhouse.OffBook] in
lemma widthClamp (x : ℝˢ) :
    0 ≤ min z.bar (max 0 x) ∧ min z.bar (max 0 x) ≤ z.cfg.bar := by
  change 0 ≤ min z.cfg.bar (max 0 x) ∧ min z.cfg.bar (max 0 x) ≤ z.cfg.bar
  trop

/-- Install full strip package using axis results. -/
lemma hem_bound : Hem.Bound z.sheets where
  unit_nonneg := z.unit_pos.le
  bound x := by
    change (z.axis _).dim ≤ z.base.unit * z.G.res z.cfg.bar
    rw [z.axis_dim (z.strip_fits (z.widthClamp x))]
    exact mul_le_mul_of_nonneg_left (by
      change z.cfg.G.res (min z.cfg.bar (max 0 x)) ≤ z.cfg.G.res z.cfg.bar
      rtrop) z.unit_pos.le
  dim h := by rw [z.axis_strip h]; exact z.axis_dim (z.strip_fits h)
  height x := z.free_axis (z.strip_fits (z.widthClamp x))
  track hx hy ok c := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_track (z.strip_fits hx) (z.strip_fits hy) ok c
  split hx hy p e := by
    rw [z.axis_strip hx,z.axis_strip hy]
    exact z.axis_pair (z.strip_fits hx) (z.strip_fits hy) p e

/-- Supplies the Gallery sections contract. -/
theorem span : z.Span := by
  let := z.hem_bound
  exact ⟨z.star_on,⟨z.scope_sheet,z.seat_covers⟩,Hem.stub _, Hem.page z.sheets⟩

end Run
end OAI.NumberTheory.EllipticRank.Casting
