/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphIndex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordCycle

/-!
# From lifted boundary walks to the incidence arrays

Each walk comes with a closed parametrized boundary. Consecutive
intervals meet, including the last and first intervals of each word.
All flags and all turns are computed from the actual lifted walks.
-/
@[expose] public section

open Topology CyclicTowers.Topology CyclicTowers.Counting
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

/-- The graph, edge labels and closed paths realizing a finite set of cyclic words. -/
structure WordMap (A : Stage.{u}) (V E D B J R : Type) where
  /-- The indexing of the source graph cells. -/
  graph : GraphIndex A V E
  /-- Identify directions with generators and orientations. -/
  dir : D ≃ B × Bool
  /-- The direction assigned to an oriented edge flag. -/
  label : E × Bool → D
  /-- The direction read at the start of an occurrence. -/
  start : R → D
  /-- The relator containing an occurrence. -/
  owner : R → J
  /-- The number of disk copies of a relator. -/
  k : J → ℕ
  /-- The oriented edge flag traced by an occurrence on the indicated copy. -/
  ends : R → ℕ → E × Bool
  /-- The ordered list of positions in each relator. -/
  word : J → List R
  /-- The cyclic successor of the occurrence lists. -/
  cycle : WordCycle word owner
  consistent : ∀ e b, label (e, !b) = dir.symm ((dir (label (e, b))).1, !(dir (label (e, b))).2)
  reads : ∀ p t, t < k (owner p) → label (ends p t) = start p
  /-- The closed characteristic path traced by each disk copy. -/
  path : ∀ j, Fin (k j) → I → A.carrier
  closed : ∀ j i, path j i 1 = path j i 0
  follows : ∀ j (i : Fin (k j)) p u v, word j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((word j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    path j i s = graph.walk (ends p i.val) t

namespace WordMap
variable {A : Stage.{u}} {V E D B J R : Type} (M : WordMap A V E D B J R)

theorem joined (p : R) (n : ℕ) (hn : n < M.k (M.owner p)) :
    M.graph.vertex (reverseEnd (M.ends p n)) =
      M.graph.vertex (M.ends (M.cycle.next p) n) := by
  let j := M.owner p
  let i : Fin (M.k j) := ⟨n, hn⟩
  apply M.graph.point_injective
  rw [← M.graph.ends, ← M.graph.starts]
  have across (u v : List R) (left : M.word j = p :: u)
      (right : M.word j = v ++ [M.cycle.next p]) :
      M.graph.walk (M.ends p n) 1 = M.graph.walk (M.ends (M.cycle.next p) n) 0 :=
    (M.follows j i p [] u left 1 1 (by simp [left])).symm.trans
      ((M.closed j i).trans (M.follows j i _ v [] right 0 0 (by simp)))
  rcases M.cycle.step j p rfl with ⟨x, y, w⟩|⟨x, w⟩|⟨w, eq⟩
  · have eq : M.word j = (x ++ [M.cycle.next p]) ++ p :: y := by
      rw [w, List.append_assoc]; rfl
    obtain ⟨s, hs⟩ := Model.Polygon.time_exists _ _ _ _ eq 1
    have hs' : (s : ℝ) * ((M.word j).length : ℝ) = ((p :: y).length : ℝ) + ((0 : I) : ℝ) := by
      simpa using hs
    exact (M.follows j i p _ _ eq 1 s hs).symm.trans (M.follows j i _ x (p :: y) w 0 s hs')
  · exact across (x ++ [M.cycle.next p]) (p :: x) w w
  · exact across [] [] w (by rw [w, eq]; rfl)

/-- Reverse the orientation of a direction without changing its generator. -/
def opp (d : D) : D := M.dir.symm ((M.dir d).1, !(M.dir d).2)

theorem diff (d : D) : M.opp d ≠ d := by
  intro he
  have eq := congrArg (fun x => (M.dir x).2) he
  simp [opp] at eq

/-- Regard the cyclic successor as a permutation of all occurrence positions. -/
def succPerm : Equiv.Perm R := Equiv.ofBijective _ M.cycle.bijective

open scoped Classical in
/-- The finite diagram obtained from the labeled edge paths. -/
def diagram [Fintype R] : Diagram D B V E J R where
  direction := M.dir
  vertex := M.graph.vertex
  label := M.label
  k := M.k
  occ b := Finset.univ.filter fun p => (M.dir (M.start p)).1 = b
  owner := M.owner
  other d p := if d = M.start p then M.opp (M.start (M.succPerm.symm p))
    else M.start (M.cycle.next p)
  flags d p := (Finset.range (M.k (M.owner p))).image fun t =>
    if d = M.start p then M.ends p t else reverseEnd (M.ends p t)

variable [Fintype R]

theorem mem_diagram_occ (a : B) (p : R) :
    p ∈ M.diagram.occ a ↔ M.diagram.letter (M.start p) = a := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem diagram_turn (p : R) :
    M.diagram.other (M.diagram.opp (M.start p)) p = M.start (M.cycle.next p) := by
  classical
  change (if M.opp (M.start p) = M.start p then _ else _) = _
  rw [ite_eq_right (M.diff _)]

/-- The cyclic word data in the resulting diagram. -/
def words : M.diagram.CyclicWords where
  start := M.start
  next := M.cycle.next
  occurs := M.mem_diagram_occ
  nonempty := M.cycle.nonempty
  same := M.cycle.same
  cyclic := M.cycle.cyclic
  turn := M.diagram_turn

theorem back (p : R) : M.diagram.other (M.words.start (M.words.next p)) (M.words.next p) =
    M.diagram.opp (M.words.start p) := by
  classical
  have he : M.succPerm.symm (M.cycle.next p) = p := M.succPerm.symm_apply_apply p
  simp only [diagram, words, ite_true, he]
  rfl

/-- The disk incidence data recorded by the edge flags of the word map. -/
def disks : Disks M.diagram M.words where
  endAt := M.ends
  consistent := M.consistent
  labels := M.reads
  joins := M.joined
  flags_start p e := by
    classical
    simp only [diagram, words, ite_true, Finset.mem_image, Finset.mem_range]
  flags_end p e := by
    classical
    have ne : M.dir.symm ((M.dir (M.start p)).1, !(M.dir (M.start p)).2) ≠ M.start p := M.diff _
    simp only [diagram, words, Diagram.opp, Diagram.letter, ite_eq_right ne, Finset.mem_image,
      Finset.mem_range]

end WordMap
end WhiteheadDirect
