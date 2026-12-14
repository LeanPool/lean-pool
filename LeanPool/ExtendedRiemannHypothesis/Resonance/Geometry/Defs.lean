/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Resonance.Geometry.Bins
public import LeanPool.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params


variable {q : ℕ} (p : Params q)

open scoped Classical in
/-- Sites of K₀. -/
def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}

open scoped Classical in
/-- Extra input site (also in Kcom). -/
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]

open scoped Classical in
/-- Input sites. -/
def Kinsites : Finset Plane := insert p.lowerSite p.K0sites

open scoped Classical in
/-- Input holding cell. -/
def Kin : Cell := Cell.hull p.Kinsites

open scoped Classical in
/-- Common sites. -/
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}

open scoped Classical in
/-- Common holding cell, available for every pulse node. -/
def Kcom : Cell := Cell.hull p.common

open scoped Classical in
/-- Tip for the up packet in a gap split. -/
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]

open scoped Classical in
/-- Tip for the down packet in a gap split. -/
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]

open scoped Classical in
/-- Holding cell for the up packet. -/
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip

open scoped Classical in
/-- Holding cell for the down packet. -/
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip

open scoped Classical in
/-- Half-length of the controller baseline. -/
def extent : ℝ := p.B ^ 6000

open scoped Classical in
/-- The controller sites include four corners. For convenience, retain
some additional sites as well (all in the closed lower half-plane). -/
def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}

open scoped Classical in
/-- Controller holding cell. -/
def S : Cell := Cell.hull p.Ssites

/-! ### Elementary inclusions -/

open scoped Classical in
theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites, K0sites]

open scoped Classical in
theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]

open scoped Classical in
theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]

open scoped Classical in
theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left

open scoped Classical in
theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left

open scoped Classical in
theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)

open scoped Classical in
theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])

open scoped Classical in
theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

open scoped Classical in
theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

variable {p}

open scoped Classical in
/-- A wall for a bin gives large support everywhere outside the open sector. -/
def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P

end Params

/-- Choice of walls for the pulse fan. -/
structure Walls {q : ℕ} (p : Params q) where
  /-- The planar cell assigned to each bin. -/
  poly : p.Bin → Cell
  wall (i : p.Bin) : i.Wall (poly i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
