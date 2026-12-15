/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TransitionTruncateAtCornerHit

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

/-- Every actual section point in the strict corner/outgoing overlap gives a
competing shorter supported transition, with its original centered coordinate.
Source: manuscript §2.4; extract the coordinate and apply the truncation argument. -/
theorem exists_shorter_transition_of_corner_hit
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {N : Neighborhoods D}
    {p : Parameters s} {k : Edge s} {x y L : ℝ} {α : ℝ → Plane}
    (h : IsTransition D N p k x y L α)
    (entry exit : ℝ) (he : 0 < entry) (hex : entry < exit) (hxL : exit < L)
    (hin : ∀ t ∈ Icc 0 entry, α t ∈ N.incoming k)
    (hmid : ∀ t ∈ Icc entry exit, α t ∈ N.sector p k)
    (t : ℝ) (ht : t ∈ Ioo entry exit)
    (ho : α t ∈ N.outgoing k) (hs : α t ∈ (D.localData k).crossSection.image) :
    ∃ z, IsTransition D N p k x z t α ∧ t < L := by
  obtain ⟨r, hr, hrα⟩ := hs
  refine ⟨r - movingCenter D p k, ?_, ht.2.trans hxL⟩
  apply transition_truncate_at_corner_hit h entry exit he hex hxL hin hmid t
    (r - movingCenter D p k) ht ho
  · change -(D.localData k).crossSection.radius - movingCenter D p k <
        r - movingCenter D p k ∧ r - movingCenter D p k <
        (D.localData k).crossSection.radius - movingCenter D p k
    constructor <;> linarith [hr.1, hr.2]
  · simpa only [centeredParametrization, add_sub_cancel] using hrα.symm

end Hilbert16.HostCyclicPassage
