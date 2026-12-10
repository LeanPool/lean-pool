/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UnitInterval
/-!
# Endpoints of gaps in a closed subset of the interval

A closed subset containing both endpoints has a nearest point on each side
of every interval point. Outside the closed subset these are the endpoints
of a complementary interval and are constant throughout that gap.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set

namespace TopologyByExample.Peano

/-- A closed subset of the unit interval containing its two endpoints. -/
structure IntervalClosedSet where
  /-- The subset, viewed in the real line. -/
  carrier : Set ℝ
  /-- The subset is closed. -/
  isClosed : IsClosed carrier
  /-- All its points lie in the unit interval. -/
  subset_unitInterval : carrier ⊆ unitInterval
  /-- The left endpoint is present. -/
  zero_mem : 0 ∈ carrier
  /-- The right endpoint is present. -/
  one_mem : 1 ∈ carrier

namespace IntervalClosedSet

variable (C : IntervalClosedSet)

/-- The carrier is compact. -/
theorem isCompact : IsCompact C.carrier :=
  isCompact_Icc.of_isClosed_subset C.isClosed C.subset_unitInterval

instance : CompactSpace C.carrier := isCompact_iff_compactSpace.mp C.isCompact

/-- The part of the closed subset to the left of an interval point is compact. -/
theorem isCompact_left (t : unitInterval) : IsCompact (C.carrier ∩ Iic (t : ℝ)) :=
  C.isCompact.inter_right isClosed_Iic

/-- The part of the closed subset to the right of an interval point is compact. -/
theorem isCompact_right (t : unitInterval) : IsCompact (C.carrier ∩ Ici (t : ℝ)) :=
  C.isCompact.inter_right isClosed_Ici

/-- Zero witnesses nonemptiness on the left. -/
theorem nonempty_left (t : unitInterval) : (C.carrier ∩ Iic (t : ℝ)).Nonempty :=
  ⟨0, C.zero_mem, t.property.1⟩

/-- One witnesses nonemptiness on the right. -/
theorem nonempty_right (t : unitInterval) : (C.carrier ∩ Ici (t : ℝ)).Nonempty :=
  ⟨1, C.one_mem, t.property.2⟩

/-- The nearest point of the closed subset on the left. -/
def left (t : unitInterval) : C.carrier :=
  ⟨sSup (C.carrier ∩ Iic (t : ℝ)), ((C.isCompact_left t).sSup_mem (C.nonempty_left t)).1⟩

/-- The nearest point of the closed subset on the right. -/
def right (t : unitInterval) : C.carrier :=
  ⟨sInf (C.carrier ∩ Ici (t : ℝ)), ((C.isCompact_right t).sInf_mem (C.nonempty_right t)).1⟩

/-- The left endpoint precedes the interval point. -/
theorem left_le (t : unitInterval) : (C.left t : ℝ) ≤ t :=
  ((C.isCompact_left t).sSup_mem (C.nonempty_left t)).2

/-- The right endpoint follows the interval point. -/
theorem le_right (t : unitInterval) : (t : ℝ) ≤ C.right t :=
  ((C.isCompact_right t).sInf_mem (C.nonempty_right t)).2

/-- Every carrier point on the left lies before the selected left endpoint. -/
theorem le_left {t : unitInterval} {x : ℝ} (hx : x ∈ C.carrier) (hxt : x ≤ t) :
    x ≤ C.left t := le_csSup (C.isCompact_left t).bddAbove ⟨hx, hxt⟩

/-- Every carrier point on the right lies after the selected right endpoint. -/
theorem right_le {t : unitInterval} {x : ℝ} (hx : x ∈ C.carrier) (htx : (t : ℝ) ≤ x) :
    (C.right t : ℝ) ≤ x := csInf_le (C.isCompact_right t).bddBelow ⟨hx, htx⟩

/-- At a carrier point the selected left endpoint is the point itself. -/
theorem left_eq {t : unitInterval} (ht : (t : ℝ) ∈ C.carrier) : (C.left t : ℝ) = t :=
  le_antisymm (C.left_le t) (C.le_left ht le_rfl)

/-- At a carrier point the selected right endpoint is the point itself. -/
theorem right_eq {t : unitInterval} (ht : (t : ℝ) ∈ C.carrier) : (C.right t : ℝ) = t :=
  le_antisymm (C.right_le ht le_rfl) (C.le_right t)

/-- Outside the closed subset the left endpoint is strictly earlier. -/
theorem left_lt {t : unitInterval} (ht : (t : ℝ) ∉ C.carrier) : (C.left t : ℝ) < t :=
  lt_of_le_of_ne (C.left_le t) (fun he ↦ ht (he ▸ (C.left t).property))

/-- Outside the closed subset the right endpoint is strictly later. -/
theorem lt_right {t : unitInterval} (ht : (t : ℝ) ∉ C.carrier) : (t : ℝ) < C.right t :=
  lt_of_le_of_ne (C.le_right t) (fun he ↦ ht (he.symm ▸ (C.right t).property))

/-- The open interval between the selected endpoints contains no carrier point. -/
theorem not_mem_between (t : unitInterval) {x : ℝ}
    (hx : x ∈ Ioo (C.left t : ℝ) (C.right t : ℝ)) : x ∉ C.carrier := by
  intro hxC
  rcases le_total x (t : ℝ) with h | h
  · exact (not_lt_of_ge (C.le_left hxC h)) hx.1
  · exact (not_lt_of_ge (C.right_le hxC h)) hx.2

/-- The selected left endpoint is constant throughout a complementary interval. -/
theorem left_eq_of_between {t s : unitInterval}
    (hs : (s : ℝ) ∈ Ioo (C.left t : ℝ) (C.right t : ℝ)) : C.left s = C.left t := by
  apply Subtype.ext
  apply le_antisymm
  · by_contra h
    exact C.not_mem_between t ⟨not_le.mp h, (C.left_le s).trans_lt hs.2⟩ (C.left s).property
  · exact C.le_left (C.left t).property hs.1.le

/-- The selected right endpoint is constant throughout a complementary interval. -/
theorem right_eq_of_between {t s : unitInterval}
    (hs : (s : ℝ) ∈ Ioo (C.left t : ℝ) (C.right t : ℝ)) : C.right s = C.right t := by
  apply Subtype.ext
  apply le_antisymm
  · exact C.right_le (C.right t).property hs.2.le
  · by_contra h
    exact C.not_mem_between t ⟨hs.1.trans_le (C.le_right s), not_le.mp h⟩ (C.right s).property

/-- Overlapping complementary intervals have the same endpoints. -/
theorem endpoints_eq_of_overlap {t s : unitInterval} {x : ℝ}
    (hxt : x ∈ Ioo (C.left t : ℝ) (C.right t : ℝ))
    (hxs : x ∈ Ioo (C.left s : ℝ) (C.right s : ℝ)) :
    C.left t = C.left s ∧ C.right t = C.right s := by
  have hxI : x ∈ unitInterval :=
    ⟨(C.subset_unitInterval (C.left t).property).1.trans hxt.1.le,
      hxt.2.le.trans (C.subset_unitInterval (C.right t).property).2⟩
  let u : unitInterval := ⟨x, hxI⟩
  exact ⟨(C.left_eq_of_between (s := u) hxt).symm.trans (C.left_eq_of_between hxs),
    (C.right_eq_of_between (s := u) hxt).symm.trans (C.right_eq_of_between hxs)⟩

end IntervalClosedSet
end TopologyByExample.Peano
