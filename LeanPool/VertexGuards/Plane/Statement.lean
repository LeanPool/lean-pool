/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ZMod.Basic

/-! # The theorem

*Let `P` be a closed region of the plane bounded by `h + 1` pairwise disjoint simple polygons with
`n` corners altogether. Then there are at most `(n + h) / 3` (rounded down) of these corners that
together see all of `P`.*

Section 12 of the preprint states the result for possibly disconnected `P`. For connected `P`,
it is Theorem 1.2. This file contains the definitions used in `MainStatement` and `Challenge.lean`.
The region is given as a set, and the polygons specify its boundary.

The definitions of `Polygon` and `IsRegion` adapt `Rooms/Statement.lean` from Nicholas
Amirsoleimani's Apache-2.0 formalization of Shermer's conjecture for orthogonal polygons,
at revision `ef2b274f337d26cc9b72b147fbf4c7d1db659dc2`. -/

@[expose] public section

namespace VertexGuards

/-- The plane. -/
abbrev Pt := ℝ × ℝ

/-- A simple closed polygon. The corners are numbered cyclically; edge `i` goes from corner `i` to
corner `i + 1`. Corners of exactly 180 degrees are allowed. Polygons with one or two corners
are excluded by `ne_next` and `consecutive`. -/
structure Polygon where
  /-- the number of corners -/
  N : ℕ
  [pos : NeZero N]
  /-- The cyclic sequence of polygon vertices. -/
  corner : ZMod N → Pt
  /-- every edge has two different ends -/
  ne_next : ∀ i, corner i ≠ corner (i + 1)
  /-- neighboring edges meet only in their common corner -/
  consecutive : ∀ i, segment ℝ (corner i) (corner (i + 1)) ∩
      segment ℝ (corner (i + 1)) (corner (i + 1 + 1)) = {corner (i + 1)}
  /-- edges that are not neighbors have no point in common -/
  simple : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (corner i) (corner (i + 1))) (segment ℝ (corner j) (corner (j + 1)))

attribute [instance] Polygon.pos

namespace Polygon

/-- Edge `i` as a set of points. -/
def edge (C : Polygon) (i : ZMod C.N) : Set Pt := segment ℝ (C.corner i) (C.corner (i + 1))

/-- The polygon as a set of points (a closed curve). -/
def carrier (C : Polygon) : Set Pt := ⋃ i, C.edge i

end Polygon

/-- `P` is a closed region bounded by the pairwise disjoint polygons `C 0, .., C h`: `P` is compact,
it is the closure of its interior, and its boundary is the union of the polygons. (`P` need not be
connected; the theorem is true without it.) -/
structure IsRegion {h : ℕ} (C : Fin (h + 1) → Polygon) (P : Set Pt) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier
  compact : IsCompact P
  regular : closure (interior P) = P
  boundary : frontier P = ⋃ i, (C i).carrier

/-- **The theorem** (statement). A guard `g` sees `x` if the segment from `g` to `x` lies in `P`.
The number of polygons is `h + 1`, so `h` is the number of holes if `P` is connected;
`n = ∑ i, (C i).N`. -/
def MainStatement : Prop :=
  ∀ (h : ℕ) (C : Fin (h + 1) → Polygon) (P : Set Pt), IsRegion C P →
    ∃ G : Finset Pt,
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 3 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P

end VertexGuards
