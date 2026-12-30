/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRoseData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PolygonGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OccurrenceList
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.IntervalTarget

/-!
# Relabelling the edges of a polygonal map

A new name is assigned to each edge and each occurrence. A letter map
forgets the names. The old copies, the subdivision and the signs stay
fixed, so the very same characteristic maps still close up upstairs.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m}

/-- A renamed alphabet for the edge and occurrence labels of an existing diagram. -/
structure Relabel (m : Model.{u}) where
  /-- The number of renamed generators. -/
  l : ℕ
  /-- The number of renamed directions. -/
  d : ℕ
  /-- Identify renamed directions with an oriented renamed generator. -/
  dir : Fin d ≃ Fin l × Bool
  /-- The renamed generator of a source edge. -/
  name : Fin m.edges → Fin l
  /-- The renamed generator at an occurrence position. -/
  occ : Fin m.positions → Fin l
  /-- Recover the original generator from its new name. -/
  forget : Fin l → Fin m.letters
  onto : Function.Surjective name
  old : ∀ e, forget (name e) = m.X.letter (m.X.label (e, true))
  lift : ∀ p t, t < m.X.k (m.X.owner p) → name (m.disks.endAt p t).1 = occ p

namespace Relabel
variable (N : Relabel m) (P : Polygon m)

/-- The new generator and the original orientation of an occurrence. -/
def pair (p : Fin m.positions) := (N.occ p, (m.X.direction (m.W.start p)).2)
/-- Read the renamed oriented labels along a target face boundary. -/
def word (j : Fin m.faces) := (P.tgt.positions j).map N.pair

/-- Use the original vertex and edge cell indices as the graph for the relabeling. -/
def graph (P : Polygon m) : GraphIndex m.src (Fin m.vertices) (Fin m.edges) :=
  ⟨m.vert, P.src.edge⟩

theorem name_direction_not (e : Fin m.edges) (b : Bool) :
    N.dir.symm (N.name e, (m.X.direction (m.X.label (e, !b))).2) =
      N.dir.symm ((N.dir (N.dir.symm (N.name e, (m.X.direction (m.X.label (e, b))).2))).1,
        !(N.dir (N.dir.symm (N.name e, (m.X.direction (m.X.label (e, b))).2))).2) := by
  simp only [m.disks.consistent, CyclicTowers.Counting.Diagram.opp, Equiv.apply_symm_apply]

theorem name_direction_end (p : Fin m.positions) (t : ℕ) (h : t < m.X.k (m.X.owner p)) :
    N.dir.symm (N.name (m.disks.endAt p t).1,
      (m.X.direction (m.X.label (m.disks.endAt p t))).2) = N.dir.symm (N.pair p) := by
  rw [N.lift p t h, m.disks.labels p t h]; rfl

/-- Construct the word map with the renamed occurrence and edge labels. -/
def table : WordMap m.src (Fin m.vertices) (Fin m.edges) (Fin N.d) (Fin N.l)
    (Fin m.faces) (Fin m.positions) where
  graph := graph P
  dir := N.dir
  label a := N.dir.symm (N.name a.1, (m.X.direction (m.X.label a)).2)
  start p := N.dir.symm (N.pair p)
  owner := m.X.owner
  k := m.X.k
  ends := m.disks.endAt
  word := P.tgt.positions
  cycle := P.cycle
  consistent := N.name_direction_not
  reads := N.name_direction_end
  path j k s := m.faceAt (P.face ⟨j, k⟩) (Rose.square s 0)
  closed _ _ := P.sides _ 1 0 (.inr (.inl rfl))
  follows := P.bottom

theorem oldEnd (a : m.End) : N.forget (N.name a.1) = m.X.letter (m.X.label a) := by
  rw [N.old]
  rcases a with ⟨e, _|_⟩
  · exact (m.X.letter_opp _).symm.trans (congrArg m.X.letter (m.disks.consistent e true).symm)
  · rfl

theorem oldOcc (p : Fin m.positions) : N.forget (N.occ p) = m.X.letter (m.W.start p) := by
  rw [← N.lift p 0 (m.pos _), N.oldEnd, m.disks.labels _ _ (m.pos _)]

theorem word_ne (j : Fin m.faces) : N.word P j ≠ [] := by
  simp [word, P.nonempty_word j]

variable (B : WordRose.{u} (Fin m.faces) (Fin N.l) (N.word P))

theorem interval (j : Fin m.faces) (p : Fin m.positions) (u v : List (Fin m.positions))
    (w : P.tgt.positions j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    B.loop j s = B.b.edge (N.occ p) (if (m.X.direction (m.W.start p)).2 then t else
      unitInterval.symm t) := by
  apply B.interval j (N.pair p) (u.map N.pair) (v.map N.pair) _ t s
  · simpa only [word, List.length_map] using time
  · rw [word, w, List.map_append, List.map_cons]

theorem portion (j : Fin m.faces) (s : I) :
    ∃ p u v, ∃ t : I, P.tgt.positions j = u ++ p :: v ∧
      (s : ℝ) * ((P.tgt.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ) :=
  divide _ (P.nonempty_word j) _ (mul_nonneg s.property.1 (Nat.cast_nonneg _))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) s.property.2)

end Relabel
end WhiteheadDirect.Model.Polygon
