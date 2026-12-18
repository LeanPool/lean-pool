/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Subrose
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RoseSubcomplex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.QuotientMoves

/-!
# One reading of the target works for all balanced collapses

The word for a face is obtained by listing its actual occurrences.
Every point on its attaching path lies at the vertex or on a recorded
edge. This pointwise condition is stronger than an identity in a free
group, where a detour across an unrecorded edge could cancel.
-/
@[expose] public section

open Topology CyclicTowers.Topology CyclicTowers.Counting
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

variable {m : Model.{u}}

/-- The ambient presentation can be infinite. It is supplied once,
independently of the family of supports to be collapsed. -/
structure TargetData (m : Model.{u}) where
  /-- The ordered occurrence list for each target relator. -/
  positions : Fin m.faces → List (Fin m.positions)
  owner : ∀ j p, p ∈ positions j ↔ m.X.owner p = j
  unique : ∀ j, (positions j).Nodup
  /-- The two-disk attachment presentation of the target stage. -/
  disks : Attachment m.tgt.carrier (Fin m.faces) 2
  /-- The bouquet marking in which the attaching loops read the cyclic relator words. -/
  marking : Rose.Marking disks
    (fun j => readWord m.X ((positions j).map m.W.start))
  trace : ∀ j t, marking.loop j t = marking.pt ∨
    ∃ p ∈ positions j, ∃ s : I, marking.b.edge (m.X.letter (m.W.start p)) s = marking.loop j t
  ambient : Ambient.{u} (fun j => readWord m.X ((positions j).map m.W.start))

namespace TargetData

variable (T : TargetData m)

/-- The presentation associated with the marked target's ordered occurrence lists. -/
def presented : Presented.{u} m.X where
  words j := (T.positions j).map m.W.start
  recorded := by
    intro j i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact ⟨p, (m.W.occurs _ _).mpr rfl, (T.owner j p).mp hp⟩
  ambient := T.ambient

theorem support (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (h : Supported m.X F L) : T.marking.Supported F L := by
  intro j t
  rcases T.trace j.val t with he|⟨p, hp, s, hs⟩
  · exact .inl (congrArg Subtype.val he)
  · have hl := h j.val j.property (m.X.letter (m.W.start p)) p
      ((m.W.occurs _ _).mpr rfl) ((T.owner j.val p).mp hp)
    exact .inr ⟨⟨_, hl⟩, s, congrArg Subtype.val hs⟩

theorem closed (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters))
    (h : Supported m.X F L) : IsClosed (T.marking.selected F L) :=
  letI := Rose.Charts.cw T.marking
  (T.marking.subcomplex F L (T.support F L h)).closed

end TargetData
end WhiteheadDirect.Model
