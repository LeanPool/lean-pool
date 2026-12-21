/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortModel
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortWalk
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BoundaryIncidence

/-!
# Polygonal marking of a shortened cellular map from its incidence data

An alignment specifies the new target reading and the finite
identifications of directions, vertices, positions and lifted ends.
The source charts, incidence test and disk identities are consequences.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened.Numbering
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} {S : P.Shortened F L h} (N : S.Numbering)

/-- The original edge flag corresponding to a shortened edge flag. -/
def oldEnd (a : N.model.End) : m.End := ((N.edge a.1).val, a.2)
/-- The original oriented direction corresponding to a shortened direction. -/
def oldDir (i : Fin N.dirs) : Fin m.dirs :=
  m.X.direction.symm ((N.letter (N.X.letter i)).val, (N.X.direction i).2)

/-- Identify shortened edges with the one-cells of the shortened source. -/
def edgeEquiv : Fin N.edges ≃ RelCWComplex.cell S.src.carrier 1 :=
  N.edge.trans (P.newEdges F L h)

theorem walk_eq (a : N.model.End) (t : I) :
    N.model.walk N.edgeEquiv a t =
      S.sourceHomeo (P.sourceProj F L h (m.walk P.src.edge (N.oldEnd a) t)) :=
  S.walk (N.oldEnd a) (N.edge a.1).property t

/-- Project the original label path to the recharted target. -/
def projectedLabel (i : Fin N.dirs) : C(I, S.tgt.carrier) :=
  ⟨S.targetHomeo ∘ P.targetProj F L h ∘ P.src.label (N.oldDir i),
    S.targetHomeo.continuous.comp ((P.targetProj F L h).continuous.comp
      (P.src.label (N.oldDir i)).continuous)⟩

/-- A shortened target marking compatible with the projected paths. -/
structure Alignment where
  /-- The target marking of the shortened model. -/
  tgt : TargetData N.model
  starts : ∀ a : N.model.End,
    S.sourceHomeo (P.sourceProj F L h (m.vertexPoint (m.X.vertex (N.oldEnd a)))) =
      N.model.vertexPoint (N.X.vertex a)
  labels : ∀ a : N.model.End, m.X.label (N.oldEnd a) = N.oldDir (N.X.label a)
  lifted : ∀ p t, t < N.X.k (N.X.owner p) →
    N.oldEnd (N.disks.endAt p t) = m.disks.endAt (N.position p).val t
  words : ∀ j, (tgt.positions j).map (fun p => (N.position p).val) =
    (P.tgt.positions (N.face j).val).filter (keepPos m L)
  order : ∀ j p (u v : List (Fin N.positions)),
    tgt.positions j = u ++ p :: v → N.W.next p = (v ++ u).getLast?.getD p
  disks : ∀ j z, tgt.disks.chart j z = chart S.tgt (P.newFaces F L h (N.face j)) z
  edges : ∀ a t, (tgt.marking.b.edge a t).val =
    S.targetHomeo (P.targetProj F L h (P.tgt.marking.b.edge (N.letter a).val t).val)

namespace Alignment
variable {N} (A : N.Alignment)

theorem bottom (j : Fin N.faces) (k : Fin (N.X.k j)) (p : Fin N.positions)
    (u v : List (Fin N.positions)) (word : A.tgt.positions j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((A.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    N.model.faceAt (N.faceEquiv ⟨j, k⟩) (Rose.square s 0) =
      N.model.walk N.edgeEquiv (N.disks.endAt p k.val) t := by
  let f := fun p => (N.position p).val
  have old : (P.tgt.positions (N.face j).val).filter (keepPos m L) =
      u.map f ++ f p :: v.map f := by
    erw [← A.words j, word, List.map_append, List.map_cons]
  have scale : (s : ℝ) *
      (((P.tgt.positions (N.face j).val).filter (keepPos m L)).length : ℝ) =
      ((v.map f).length : ℝ) + (t : ℝ) := by
    erw [← A.words j, List.length_map, List.length_map]
    exact time
  have own := (A.tgt.owner j p).mp (by
    rw [word]
    exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  have bound : k.val < N.X.k (N.X.owner p) := by
    change N.X.owner p = j at own
    rw [own]
    exact k.isLt
  erw [N.walk_eq (N.disks.endAt p k.val) t, A.lifted p k.val bound]
  let r := finCongr (N.copies j) k
  exact (S.src_chart ⟨(N.face j).val, r⟩ (N.face j).property _).trans
    (congrArg S.sourceHomeo ((S.disk _ (N.face j).property).bottom r (f p)
      (u.map f) (v.map f) old t s scale))

theorem sides (j : Σ j : Fin N.faces, Fin (N.X.k j)) (s t : I) (side : s = 0 ∨ s = 1 ∨ t = 1) :
    N.model.faceAt (N.faceEquiv j) (Rose.square s t) =
      N.model.faceAt (N.faceEquiv j) (Rose.square 0 0) := by
  let k := finCongr (N.copies j.1) j.2
  let i : Σ j : Fin m.faces, Fin (m.X.k j) := ⟨(N.face j.1).val, k⟩
  have hj : i.1 ∉ F := (N.face j.1).property
  exact (S.src_chart i hj _).trans ((congrArg S.sourceHomeo
    ((S.disk _ hj).sides k s t side)).trans (S.src_chart i hj _).symm)

/-- The source marking obtained from the shortened edge parametrizations. -/
def source : SourceData N.model where
  edge := N.edgeEquiv
  label := N.projectedLabel
  starts a := by
    rw [N.walk_eq, P.src.starts]
    exact A.starts a
  reads a t := by
    have eq := S.reads (N.oldEnd a) (N.edge a.1).property t
    rw [A.labels] at eq
    exact eq
  incidence := boundary_incidence A.tgt N.edgeEquiv N.faceEquiv A.bottom (sides (N := N))

/-- The complete polygonal marking of the shortened model. -/
def polygon : Polygon N.model where
  src := A.source
  tgt := A.tgt
  face := N.faceEquiv
  maps j z := (N.maps j z).trans (A.disks j.1 z).symm
  order := A.order
  bottom := A.bottom
  sides := sides (N := N)
  signed i t := by
    change S.targetHomeo (P.targetProj F L h (P.src.label (N.oldDir i) t)) =
      (A.tgt.marking.b.edge (N.X.letter i) (if (N.X.direction i).2 then t else unitInterval.symm
        t)).val
    erw [A.edges (N.X.letter i), P.signed]
    simp only [oldDir, CyclicTowers.Counting.Diagram.letter, Equiv.apply_symm_apply]

end Alignment
end WhiteheadDirect.Model.Polygon.Shortened.Numbering
