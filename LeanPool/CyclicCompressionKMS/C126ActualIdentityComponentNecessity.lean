/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualLocalResolvent
public import LeanPool.CyclicCompressionKMS.C126MatrixCoefficientContinuation
public import LeanPool.CyclicCompressionKMS.C126ActualTargetResidualOffblocksNecessity

/-!
# C126: actual residual necessity on the identity component

The local resolvent supplies full-space central offblocks near the identity.
Finite-dimensional coefficient continuation transports those same full-space
coefficients to the identity component. The pointwise physical theorem then
supplies target invariance at each source-stabilizing element.

Only ordinary continuous unitary representations of a topological group and
the genuine all-element physical intertwiner are used. No curve, derivative,
charge, compressed representation law, or assumed offblock premise is supplied.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator Topology
open Matrix

namespace C126ActualIdentityComponentNecessity
open C126ActualTargetResidualOffblocksNecessity

open C126ActualRecurrentPhysicalAssembly C126ActualCentralWeightsNecessity
open C126RecurrentInclusionTransport C126HaarOrbitDataDraft

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {G C A B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- All full catalyst offblocks for the actual central family vanish on G₀.
The whole UC is continued; its recurrent compression is never assumed to be
a representation. -/
theorem actual_central_full_offblocks_on_identityComponent
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Rep G C) (UA : Rep G A) (UB : Rep G B)
    (hint : ∀ g, (UC.matrix g ⊗ₖ UB.matrix g) * d.V =
      d.V * (UC.matrix g ⊗ₖ UA.matrix g))
    (g : G) (hg : g ∈ connectedComponent (1 : G)) :
    ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → extend d.inclusion p * UC.matrix g * extend d.inclusion q = 0 := by
  intro p hp q hq hpq
  exact C126.matrix_block_eq_zero_on_identityComponent UC.matrix UC.one UC.mul
    (extend d.inclusion p) (extend d.inclusion q)
    (C126ActualLocalResolvent.actual_central_full_offblock_eventually_zero
      d UC UA UB hint p hp q hq hpq) g hg

/-- Universal identity-component necessity for an actual returned source.
The conclusion is invariance of its actual target output, for every element
of G₀ that stabilizes the source. No desired target state is an input. -/
theorem actual_target_invariance_on_identityComponent
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Rep G C) (UA : Rep G A) (UB : Rep G B)
    (hint : ∀ g, (UC.matrix g ⊗ₖ UB.matrix g) * d.V =
      d.V * (UC.matrix g ⊗ₖ UA.matrix g))
    (g : G) (hg : g ∈ connectedComponent (1 : G))
    (hsource : UA.matrix g * d.eta * (UA.matrix g)ᴴ = d.eta) :
    UB.matrix g * C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 *
        (UB.matrix g)ᴴ =
      C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 := by
  exact actual_target_residual_invariance_of_full_offblocks
    d (UC.matrix g) (UA.matrix g) (UB.matrix g)
    (UC.unitary g).1 (UC.unitary g).2 (UB.unitary g).1 hsource (hint g)
    (actual_central_full_offblocks_on_identityComponent d UC UA UB hint g hg)

end C126ActualIdentityComponentNecessity
