/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OccurrenceList

/-!
# Lifting a retained list of old positions

This construction is shared by the two operations that remove cells.
The copies can either keep their original numbers or be renumbered
independently over each retained face.
-/
@[expose] public section

open Topology CyclicTowers.Topology CyclicTowers.Counting
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

/-- Lifting data for the graph paths and occurrence lists of an original diagram. -/
structure PullWalk (m : Model.{u}) (A : Stage.{u}) (V E D B J R : Type) where
  /-- The CW graph indexing in the lifted stage. -/
  graph : GraphIndex A V E
  /-- Identify the new directions with oriented generators. -/
  dir : D ≃ B × Bool
  /-- Map each lifted generator label to its original generator. -/
  letter : B → Fin m.letters
  /-- Map each lifted edge to its original edge. -/
  edge : E → Fin m.edges
  /-- Map each lifted position to its original position. -/
  position : R → Fin m.positions
  /-- The lifted relator that contains a position. -/
  owner : R → J
  /-- The multiplicity of each lifted relator type. -/
  k : J → ℕ
  pos : ∀ j, 0 < k j
  /-- Record the original disk copy associated with each lifted copy. -/
  copy : ∀ j, Fin (k j) → ℕ
  /-- The original projected cyclic list of a lifted relator. -/
  old : J → List (Fin m.positions)
  /-- Refine the projected lists to lists of lifted positions. -/
  lists : OccurrenceList position owner old
  inj : Function.Injective letter
  hit : ∀ a : E × Bool, ∃ b, letter b = m.X.letter (m.X.label (edge a.1, a.2))
  bound : ∀ p (t : Fin (k (owner p))), copy (owner p) t < m.X.k (m.X.owner (position p))
  lift : ∀ p (t : Fin (k (owner p))), ∃ e,
    edge e = (m.disks.endAt (position p) (copy (owner p) t)).1
  /-- The closed lifted boundary path for each disk copy. -/
  path : ∀ j, Fin (k j) → I → A.carrier
  closed : ∀ j i, path j i 1 = path j i 0
  follows : ∀ j (i : Fin (k j)) p u v, old j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((old j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    ∀ a : E × Bool, (edge a.1, a.2) = m.disks.endAt p (copy j i) →
    path j i s = graph.walk a t

namespace PullWalk
variable {m : Model.{u}} {A : Stage.{u}} {V E D B J R : Type} (T : PullWalk m A V E D B J R)

theorem alphabet : Alphabet m.X.direction T.dir T.letter := ⟨T.inj⟩
/-- Project a lifted edge flag onto its original edge flag. -/
def oldEnd (a : E × Bool) : m.End := (T.edge a.1, a.2)
/-- Choose the direction whose image is the label of the projected edge flag. -/
def label (a : E × Bool) : D := (T.alphabet.onto (m.X.label (T.oldEnd a)) (T.hit a)).choose

theorem labels (a : E × Bool) : m.X.label (T.oldEnd a) = T.alphabet.send (T.label a) :=
  (T.alphabet.onto (m.X.label (T.oldEnd a)) (T.hit a)).choose_spec.symm

/-- Choose a lifted edge flag for the given position and disk copy. -/
def liftAt (p : R) (t : Fin (T.k (T.owner p))) : E × Bool :=
  ((T.lift p t).choose, (m.disks.endAt (T.position p) (T.copy (T.owner p) t)).2)

/-- Look up the lifted flag for the copy index, using the first copy outside its range. -/
def ends (p : R) (t : ℕ) : E × Bool :=
  T.liftAt p (if ht : t < T.k (T.owner p) then ⟨t, ht⟩ else ⟨0, T.pos _⟩)

theorem lifted (p : R) (t : ℕ) (ht : t < T.k (T.owner p)) :
    T.oldEnd (T.ends p t) = m.disks.endAt (T.position p) (T.copy (T.owner p) ⟨t, ht⟩) := by
  unfold ends
  rw [dite_eq_left ht]
  exact Prod.ext (T.lift p ⟨t, ht⟩).choose_spec rfl

theorem lifted_at (p : R) (j : J) (i : Fin (T.k j)) (own : T.owner p = j) :
    T.oldEnd (T.ends p i.val) = m.disks.endAt (T.position p) (T.copy j i) := by
  subst j
  exact T.lifted p i.val i.isLt

/-- The direction read at the first lift of a position. -/
def start (p : R) : D := T.label (T.ends p 0)

theorem dir_eq (p : R) (t : ℕ) (ht : t < T.k (T.owner p)) :
    T.alphabet.send (T.label (T.ends p t)) = m.W.start (T.position p) := by
  rw [← T.labels, T.lifted p t ht, m.disks.labels _ _ (T.bound p ⟨t, ht⟩)]

theorem starts (p : R) : T.alphabet.send (T.start p) = m.W.start (T.position p) :=
  T.dir_eq p 0 (T.pos _)

theorem letters (p : R) : T.letter (T.dir (T.start p)).1 =
    m.X.letter (m.W.start (T.position p)) := by
  rw [← T.starts]
  simp only [Alphabet.send, Diagram.letter, Equiv.apply_symm_apply]

/-- Package the lifting construction as a word map in the lifted stage. -/
def data : WordMap A V E D B J R where
  graph := T.graph
  dir := T.dir
  label := T.label
  owner := T.owner
  k := T.k
  start := T.start
  ends := T.ends
  word := T.lists.word
  cycle := T.lists.cycle
  consistent e b := by
    apply T.alphabet.injective
    rw [T.alphabet.inverse, ← T.labels, ← T.labels]
    exact m.disks.consistent _ _
  reads p t ht := T.alphabet.injective ((T.dir_eq p t ht).trans (T.starts p).symm)
  path := T.path
  closed := T.closed
  follows j i p u v w t s time := by
    have old : T.old j = u.map T.position ++ T.position p :: v.map T.position := by
      rw [← T.lists.map, w, List.map_append, List.map_cons]
    have own := (T.lists.cycle.mem j p).mp (by simp [w])
    refine T.follows j i _ _ _ old t s ?_ _ (T.lifted_at p j i own)
    rw [← T.lists.map, List.length_map, List.length_map]
    exact time

end PullWalk
end WhiteheadDirect.Model
