/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import Mathlib.Topology.Order.Basic

/-! # The exact corner-hit obstruction to endpoint uniqueness
Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This module supplies a checked reduction, not a geometric avoidance assertion.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Source: manuscript §2.4, supported-transition endpoint comparison.
If a transition meets its terminal section while still strictly inside its corner
phase, and this point is in the outgoing support, truncate the path at that hit.
Openness and continuity give a short outgoing leg immediately before the hit; the
original incoming leg and the shortened corner leg supply the other two pieces.
No new integral curve is constructed and no first-hit property is assumed. -/
theorem transition_truncate_at_corner_hit
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} {x y L : ℝ} {α : ℝ → Plane}
    (h : IsTransition D N p k x y L α)
    (entry exit : ℝ) (he : 0 < entry) (_hex : entry < exit) (hxL : exit < L)
    (hin : ∀ t ∈ Icc 0 entry, α t ∈ N.incoming k)
    (hmid : ∀ t ∈ Icc entry exit, α t ∈ N.sector p k)
    (t z : ℝ) (ht : t ∈ Ioo entry exit)
    (ho : α t ∈ N.outgoing k)
    (hz : z ∈ centeredInterval D p k)
    (hend : α t = centeredParametrization D p k z) :
    IsTransition D N p k x z t α := by
  rcases h with ⟨hp, hx, hxin, _, _, hode, hstart, _⟩
  have ht0 : 0 < t := he.trans ht.1
  have htL : t < L := ht.2.trans hxL
  have hcont : ContinuousAt α t := hode.continuousOn.continuousAt
    (Icc_mem_nhds ht0 htL)
  obtain ⟨a, b, ⟨hat, htb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hcont.preimage_mem_nhds ((N.outgoing_open k).mem_nhds ho))
  obtain ⟨cut, hcut, hcutt⟩ := exists_between (max_lt ht.1 hat)
  have hecut : entry < cut := (le_max_left _ _).trans_lt hcut
  have hacut : a < cut := (le_max_right _ _).trans_lt hcut
  refine ⟨hp, hx, hxin, hz, ht0, hode.mono ?_, hstart, hend,
    entry, cut, he, hecut, hcutt, hin, ?_, ?_⟩
  · exact fun u hu ↦ ⟨hu.1, hu.2.trans htL.le⟩
  · exact fun u hu ↦ hmid u ⟨hu.1, hu.2.trans (hcutt.trans ht.2).le⟩
  · intro u hu
    exact hab ⟨hacut.trans_le hu.1, hu.2.trans_lt htb⟩

end Hilbert16.HostCyclicPassage
