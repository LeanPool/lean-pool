/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Grid

/-!
# Public reports: the expanded index and its filters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {c : Scale}

namespace Stage

variable (s : Stage c)

open scoped Classical in
/-- Assignment of cells (within grids) to old blocks -/
def cell : s.Grid × s.Pos ≃ s.src.Block :=
  Fintype.equivOfCardEq (by oom)

open scoped Classical in
/-- One cell score per cell of all grids -/
@[oom_inline] abbrev Report := s.Grid → s.Descriptor

open scoped Classical in
/-- Scores with the two parameters of a cell score multiplied by the numbers of grids and positions.
-/
@[oom_inline] abbrev Total :=
  Score (Nat.card s.Grid * (Nat.card s.Pos * s.cellM))
    (Nat.card s.Grid * (Nat.card s.Pos * s.cellP))

open scoped Classical in
/-- The aggregate over all grids of the aggregated reports. -/
def total (a : s.Report) : s.Total :=
  aggregate (fun i => aggregate (a i))

open scoped Classical in
/-- New representation index -/
@[oom_inline] abbrev Index (r : Rep s.src) := r.index.α × s.Report

open scoped Classical in
lemma index_small (r : Rep s.src) : width (s.Index r) ≤ s.dst.bits := by oom

open scoped Classical in
/-- The threshold `s.src.U / c.r0` used by `Pass`. -/
@[oom_hint] def cutLine := s.src.U / c.r0
open scoped Classical in
/-- The threshold `1024 * s.src.cap`. -/
@[oom_hint] def clipLine := 1024 * s.src.cap
open scoped Classical in
/-- The threshold `2 ^ 50 * s.src.U`. -/
@[oom_hint] def roomLine := 2 ^ ⌜50⌝ * s.src.U

open scoped Classical in
/-- Every meter entry of the total score `k` is at most `cutLine`. -/
def Pass (k : s.Total) : Prop :=
  ∀ i j, k.meter i j ≤ s.cutLine

open scoped Classical in
/-- Meter cut and exponent clip. Removing unsafe terms will be
covered by `Near` error. -/
def Safe (k : s.Total) : Prop :=
  s.Pass k ∧ k.exp.val.natAbs ≤ s.clipLine

open scoped Classical in
/-- Light visit allowance (across all grids) -/
def Light (k : s.Total) : Prop :=
  k.room.val * s.dst.hop ≤ s.roomLine

open scoped Classical in
/-- The total score `k` is both `Safe` and `Light`. -/
def Keep (k : s.Total) : Prop :=
  s.Safe k ∧ s.Light k

open scoped Classical in
/-- The total score `k` is `Safe` but not `Light`. -/
def Waste (k : s.Total) : Prop :=
  s.Safe k ∧ ¬ s.Light k

open scoped Classical in
@[wire_rule] lemma total_gates : Gates s.total (c.T ^ 16) := by
  wire [total]; oom

open scoped Classical in
@[wire_rule] lemma keep_gates : Gates s.Keep (c.T ^ 16) := by
  wire [Keep, Light, Safe, Pass]
  unfold Score.meter
  oom

open scoped Classical in
/-- The number of grids times `gridMass`. -/
@[oom_hint] def totalMass := Nat.card s.Grid * s.gridMass

end Stage

variable {π : c.Partition} {s : Stage c} {r : Rep s.src}

open scoped Classical in
lemma total_exp_safe (p : Ticket s.src r.key) (k : s.Total) (h : s.Safe k) :
    (p.exp.val + k.exp.val).natAbs ≤ s.dst.cap := by oom [h.2]

namespace Spliced

variable (g : Spliced π s r)

open scoped Classical in
/-- Product of grid coefficients -/
def product (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  ∏ i, g.coeff (a i) (fun j => (p.cmd (s.cell (i, j))).frame x)

open scoped Classical in
/-- Expanded summand -/
def term (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  if p.ok then
    2 ^ (p.exp.val + (s.total a).exp.val) * g.product p a x
  else 0

open scoped Classical in
/-- Part of the expansion selected by a condition on report total score.
`Keep` gives the next representation; `Waste` the discard. -/
def part (filter : s.Total → Prop) (x : Tape c) : ℚ :=
  ∑ i : s.Index r,
    if filter (s.total i.2) then g.term (r.issue i.1) i.2 x else 0

open scoped Classical in
lemma splitSafe (x : Tape c) : g.part s.Safe x = g.part s.Keep x + g.part s.Waste x := by
  unfold part
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases l : s.Light (s.total i.2) <;> simp [Stage.Keep, Stage.Waste, l]

end Spliced
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
