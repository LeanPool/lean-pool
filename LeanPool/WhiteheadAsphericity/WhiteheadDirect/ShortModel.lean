/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.DeleteCounts

/-!
# Numbering the reparametrized cellular map

The inputs at this point concern the incidence diagram and its marking.
There is no choice of the underlying spaces, characteristic squares,
map, quotient projections, profile or height left to make.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology CyclicTowers.Counting
open OAI.EilenbergGanea.CWCover
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} (S : P.Shortened F L h)

/-- The finite diagram to be read from the surviving cells. -/
structure Numbering where
  /-- The number of oriented directions in the shortened model. -/
  dirs : ℕ
  /-- The number of generators in the shortened model. -/
  letters : ℕ
  /-- The number of vertices of the shortened source. -/
  vertices : ℕ
  /-- The number of edges of the shortened source. -/
  edges : ℕ
  /-- The number of relator types in the shortened model. -/
  faces : ℕ
  /-- The number of occurrence positions in the shortened model. -/
  positions : ℕ
  /-- The diagram of the shortened map. -/
  X : Diagram (Fin dirs) (Fin letters) (Fin vertices) (Fin edges) (Fin faces) (Fin positions)
  /-- The cyclic word structure of the shortened diagram. -/
  W : X.CyclicWords
  back : ∀ p, X.other (W.start (W.next p)) (W.next p) = X.opp (W.start p)
  /-- The incidence data for the shortened disks. -/
  disks : Disks X W
  /-- Identify the shortened vertex indices with the source zero-cells. -/
  vert : Fin vertices ≃ RelCWComplex.cell S.src.carrier 0
  /-- Identify the shortened edge indices with original edges carrying retained generators. -/
  edge : Fin edges ≃ {e : Fin m.edges // m.X.letter (m.X.label (e, true)) ∉ L}
  /-- Identify the shortened relator indices with the retained original relators. -/
  face : Fin faces ≃ {j : Fin m.faces // j ∉ F}
  /-- Identify the shortened generator indices with the retained original letters. -/
  letter : Fin letters ≃ {a : Fin m.letters // a ∉ L}
  /-- Identify shortened positions with original occurrences belonging to retained relators and
  letters. -/
  position : Fin positions ≃ {p : Fin m.positions //
    m.X.owner p ∉ F ∧ m.X.letter (m.W.start p) ∉ L}
  label : ∀ p, (letter (X.letter (W.start p))).val =
    m.X.letter (m.W.start (position p).val)
  owner : ∀ p, (face (X.owner p)).val = m.X.owner (position p).val
  copies : ∀ j, X.k j = m.X.k (face j).val
  incident : ¬ S.map.Nullhomotopic → Function.Surjective X.vertex

namespace Numbering
variable {S} (N : S.Numbering)

/-- Identify copies of retained relators with the corresponding retained original copies. -/
def pairEquiv (m : Model) (F : Finset (Fin m.faces)) :
    (Σ j : {i : Fin m.faces // i ∉ F}, Fin (m.X.k j.val)) ≃
      {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F} where
  toFun j := ⟨⟨j.1.val, j.2⟩, j.1.property⟩
  invFun j := ⟨⟨j.val.1, j.property⟩, j.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify the relator copies of the shortened model with the source two-cells. -/
def faceEquiv : (Σ j : Fin N.faces, Fin (N.X.k j)) ≃ RelCWComplex.cell S.src.carrier 2 :=
  (Equiv.sigmaCongr N.face (fun j => finCongr (N.copies j))).trans
    ((pairEquiv m F).trans (P.newDisks F L h))

/-- The model assembled from the shortened CW stages and diagram. -/
def model : Model.{u} where
  src := S.src
  tgt := S.tgt
  sf := S.sf
  tf := S.tf
  sc := S.connected
  f := S.map
  onto := S.onto
  dirs := N.dirs
  letters := N.letters
  vertices := N.vertices
  edges := N.edges
  faces := N.faces
  positions := N.positions
  X := N.X
  W := N.W
  back := N.back
  disks := N.disks
  pos j := (m.pos _).trans_eq (N.copies j).symm
  incident := N.incident
  vert := N.vert

/-- Compare the shortened indices with the original indices retained by the collapse. -/
def reindex : DeleteReindex m N.model F L where
  letters := N.letter
  positions := N.position
  label := N.label
  multiplicity p := (N.copies (N.X.owner p)).trans (congrArg m.X.k (N.owner p))

theorem maps (j : Σ j : Fin N.faces, Fin (N.X.k j)) (z : Disk 2) :
    N.model.f (N.model.faceAt (N.faceEquiv j) z) =
      chart S.tgt (P.newFaces F L h (N.face j.1)) z :=
  S.maps ⟨(N.face j.1).val, finCongr (N.copies j.1) j.2⟩ (N.face j.1).property z

theorem rechart : P.Rechart F L h N.model :=
  ⟨S.sourceHomeo, S.targetHomeo, fun x => (S.commutes x).symm⟩

theorem component : ComponentModel m N.model (P.tgt.closed F L h) :=
  P.component F L h N.rechart

end Numbering
end WhiteheadDirect.Model.Polygon.Shortened
