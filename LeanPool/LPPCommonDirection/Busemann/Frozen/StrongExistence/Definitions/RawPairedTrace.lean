/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.SqueezedStateTopologicalSpace

/-!
# Raw paired trace

Two functions of state and time, one for each ordered trace.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Two functions of state and time, one for each ordered trace. -/
abbrev RawPairedTrace (S : Set ℝ) (J : Type*) :=
  ((t : {u : ℝ // u ∈ S}) → J → ℝ) × ((t : {u : ℝ // u ∈ S}) → J → ℝ)

end LPP.Busemann
