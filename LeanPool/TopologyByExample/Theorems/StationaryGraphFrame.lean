/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# Ordinal data for a stationary graph over the interval

A locally bounded partition below each index and a pressing-down property on each
colour fibre are precisely the combinatorial facts used by the graph topology.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample.StationaryGraph

/-- The ordered levels, their colours, bounded gaps, and the pressing-down property. -/
structure Frame (ι : Type*) [LinearOrder ι] where
  /-- Levels represented in the graph. -/
  levels : Set ι
  /-- The position in the interval attached to each level. -/
  color : levels → unitInterval
  /-- Each represented level admits a strictly lower cut. -/
  below : ∀ x : levels, ∃ l : ι, l < x.val
  /-- A regressive ordinal cut and a countable label stabilize cofinally in each fibre. -/
  press : ∀ (t : unitInterval) (cut : levels → ι) (label : levels → ℕ),
    (∀ x, color x = t → cut x < x.val) →
    ∃ (l : ι) (n : ℕ), ∀ a : ι, ∃ x : levels,
      a < x.val ∧ color x = t ∧ cut x = l ∧ label x = n
  /-- Below a fixed level the preceding graph splits locally into bounded blocks. -/
  blocks : ∀ b : ι, ∃ c : levels → ι,
    (∀ x, x.val < b → x.val ≤ c x ∧ c x < b) ∧
    ∀ x, x.val < b → ∃ l < x.val, ∀ y, l < y.val → y.val ≤ x.val → c y = c x

end TopologyByExample.StationaryGraph
