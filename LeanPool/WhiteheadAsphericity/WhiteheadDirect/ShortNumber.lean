/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortIndices
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortAlignment

/-!
# Completing the cellular collapse

The contracted support is proper in the essential case. A surviving
word then gives an edge, so connectedness detects every vertex as an
endpoint. The remaining fields follow from the common numbering.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} {S : P.Shortened F L h}

namespace Indices
variable (C : S.Indices)
  (short : ∀ j, j ∉ F → Deletion.shorten m.X L (P.tgt.presented.words j) ≠ [])
  (proper : ∃ j, j ∉ F)

include proper short in
theorem incident : Function.Surjective C.graph.vertex := by
  obtain ⟨j, hj⟩ := proper
  obtain ⟨p, _⟩ := (C.lists short).cycle.nonempty (C.face.symm ⟨j, hj⟩)
  exact C.graph.onto S.sf S.connected ((C.table short).ends p 0).1

/-- Enumerate the shortened diagram using the selected retained occurrence data. -/
def numbering : S.Numbering where
  vert := C.vert
  dirs := C.d
  letters := C.b
  vertices := C.v
  edges := C.e
  faces := C.j
  positions := C.r
  X := (C.table short).data.diagram
  W := (C.table short).data.words
  back := (C.table short).data.back
  disks := (C.table short).data.disks
  edge := C.edge
  face := C.face
  letter := C.letter
  position := C.position
  label := (C.table short).letters
  owner := C.owner_eq
  copies _ := rfl
  incident _ := C.incident short proper

theorem reading : (C.numbering short proper).Reading (C.lists short).word where
  labels := (C.table short).labels
  lifted := (C.table short).lifted
  words := (C.lists short).map

theorem alignment (eq : F.card = L.card) :
    Nonempty (C.numbering short proper).Alignment := by
  let T := C.lists short
  refine (C.reading short proper).alignment eq T.nodup T.cycle.mem T.cycle.order ?_
  intro a
  let x : m.End := ((C.edge a.1).val, a.2)
  have st := S.walk x (C.edge a.1).property 0
  rw [P.src.starts] at st
  exact st.symm.trans (C.graph.starts a)

end Indices

theorem number (S : P.Shortened F L h)
    (eq : F.card = L.card)
    (short : ∀ j, j ∉ F → Deletion.shorten m.X L (P.tgt.presented.words j) ≠ [])
    (proper : ∃ j, j ∉ F) : ∃ N : S.Numbering, Nonempty N.Alignment := by
  obtain ⟨C⟩ := S.indices
  exact ⟨C.numbering short proper, C.alignment short proper eq⟩

end WhiteheadDirect.Model.Polygon.Shortened
