/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Bell
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Launch
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Signal
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Bud

/-! # Interface for transferring modularity along a launch -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

/-- The hypothesis class transferring `Classic.Bud` for the seed of a launch to `Classic.Signal` for
its goal. -/
class Jump : Prop where
  signal {p : Primes} {seed goal : GRep p} {N : ℕ} (h : Launch seed goal N)
    (bud : Classic.Bud p N seed.trFr) : Classic.Signal p goal.trFr

end OAI.NumberTheory.RankCircuits.XL.Sys
