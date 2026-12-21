/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ReattachSpace

/-!
# Attaching disks to a realized graph

The quotient construction uses lifted indices in the universe of the
graph. We retain the original face set in the attachment. The formulas
also hold on the universal subtype used for a stage carrier.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (boundaryInclusion)
noncomputable section
namespace WhiteheadDirect.GraphSpace
open Reattachment
universe u

variable {V E J : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v)
  (r : J → C(Period.S, G.space))

/-- The quotient space obtained by attaching disks to the graph in the required universe. -/
abbrev filled [Finite J] :=
  Gluing.realize (fun j : ULift.{u} J => r j.down)

namespace Filled

variable [Finite J] {X : Type u} [TopologicalSpace X] [T2Space X]
  (e : (G.filled r).space ≃ₜ X)

/-- Map the graph into the ambient space through the quotient presentation. -/
def incl : C(G.space, X) :=
  ⟨fun x => e ((G.filled r).incl x), e.continuous.comp (G.filled r).incl.continuous⟩

/-- Map one of the attaching disks into the ambient space. -/
def disk (j : J) : C(Disk 2, X) :=
  ⟨fun z => e ((G.filled r).disk ⟨j⟩ z), e.continuous.comp ((G.filled r).disk ⟨j⟩).continuous⟩

omit [T2Space X] in
theorem rim (j : J) (z : Period.S) :
    disk G r e j (boundaryInclusion 2 z) = incl G r e (r j z) :=
  congrArg e ((G.filled r).boundary ⟨j⟩ z)

/-- The resulting attachment presentation in the ambient space. -/
def disks : Attachment X J 2 where
  lower := range (incl G r e)
  closed_lower := (isCompact_range (incl G r e).continuous).isClosed
  chart := disk G r e
  boundary := by
    intro j z hz
    let s : Period.S := ⟨z.val, by rwa [mem_sphere, dist_zero_right]⟩
    exact ⟨r j s, (rim G r e j s).symm⟩
  interior := by
    rintro j z hz ⟨y, hy⟩
    exact (G.filled r).separate ⟨j⟩ z hz y (e.injective hy.symm)
  disjoint := by
    intro j k z w hz _ he
    obtain ⟨h, h'⟩ := (G.filled r).unique ⟨j⟩ z hz ⟨k⟩ w (e.injective he)
    exact ⟨congrArg ULift.down h, h'⟩
  quotient := by
    let : CompactSpace (range (incl G r e)) :=
      isCompact_iff_compactSpace.mp (isCompact_range (incl G r e).continuous)
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,
        continuous_sigma fun j => (disk G r e j).continuous⟩)
    intro y
    obtain ⟨w, rfl⟩ := e.surjective y
    rcases (G.filled r).cover w with ⟨x, rfl⟩|⟨⟨j⟩, z, rfl⟩
    · exact ⟨.inl ⟨incl G r e x, mem_range_self x⟩, rfl⟩
    · exact ⟨.inr ⟨j, z⟩, rfl⟩

/-- The homeomorphism identifying the graph with the lower part of the attachment. -/
def base : G.space ≃ₜ (disks G r e).lower :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (incl G r e) (e.injective.comp (G.filled r).injective))
    ((incl G r e).continuous.subtype_mk _)

theorem attach (j : J) (s : Period.S) :
    Cells.attach (disks G r e) j s = base G r e (r j s) :=
  Subtype.ext (rim G r e j s)

end Filled
end WhiteheadDirect.GraphSpace
