/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/LatticeModels/ThermodynamicLimit.lean, used under the
Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.LatticeModels.LatticeGraph

/-!
# Boxes in `ℤ^d`

This file provides the finite-volume definitions used by the lattice models of this library:

* `box d L = {-L, …, L}^d ⊆ ℤ^d`, the centred cube of side `2L+1` (Friedli–Velenik 2017, §3.2,
  `B(n)`), with `mem_box`; the cubic annulus `annulus d r R = box d R \ box d r`, with
`mem_annulus`.

Design choices. `box` is defined through `Fintype.piFinset`; it coincides with
Mathlib's `Finset.Icc (-L) L` for the product locally finite order on `Fin d → ℤ`
(`Pi.Icc_eq`). Mathlib's `Finset.box n` is the *hollow* shell `Icc (-n) n \ Icc (-(n-1)) (n-1)` of a
locally finite ordered ring, not the full cube; hence the definitions below.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation.LatticeModels

open Finset Filter Topology

variable {d : ℕ}

/-! ### Boxes -/

/-- The centred cube `box d L = {-L, …, L}^d ⊆ ℤ^d` of side length `2L+1`
(Friedli–Velenik 2017, §3.2.1, `B(n) = {-n,…,n}^d`, after eq. (3.3)). [cite:
FriedliVelenikSMLS2017, §3.2.1 (the boxes B(n), after eq. (3.3))] -/
noncomputable def box (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L

/-- Membership in `box d L`: every coordinate lies in `[-L, L]`. (Friedli–Velenik 2017, §3.2.)
[cite: FriedliVelenikSMLS2017, §3.2] -/
@[simp] theorem mem_box {L : ℕ} {x : Site d} : x ∈ box d L ↔ ∀ i, -(L : ℤ) ≤ x i ∧ x i ≤ L := by
  simp [box, Fintype.mem_piFinset]

/-- The cubic annulus `box d R \ box d r = {x | r < ‖x‖_∞ ≤ R}` (empty unless `r < R`).
(Cf. Friedli–Velenik 2017, §3.7; percolation arm events, Grimmett 1999, §9.) [cite:
FriedliVelenikSMLS2017, §3.7] -/
noncomputable def annulus (d r R : ℕ) : Finset (Site d) := box d R \ box d r

/-- Membership in the annulus. (Friedli–Velenik 2017, §3.7.) [cite: FriedliVelenikSMLS2017, §3.7] -/
@[simp] theorem mem_annulus {r R : ℕ} {x : Site d} :
    x ∈ annulus d r R ↔ x ∈ box d R ∧ x ∉ box d r := mem_sdiff

end AhlbergHoffman.Strict.Percolation.LatticeModels
