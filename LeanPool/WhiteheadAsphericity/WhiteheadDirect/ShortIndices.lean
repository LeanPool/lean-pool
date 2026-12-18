/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PullWalk
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortReading

/-!
# Numbering the surviving cells and reading the shortened boundaries

No choice of a new walk is required. The old positions are filtered
in order and the actual endpoints in the quotient reconstruct the joins.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

theorem edge_letter (m : Model) (a : m.End) :
    m.X.letter (m.X.label (a.1, true)) = m.X.letter (m.X.label a) := by
  rcases a with ⟨e, b⟩
  cases b
  · exact (congrArg m.X.letter (m.disks.consistent e false)).trans (m.X.letter_opp _)
  · rfl

namespace Polygon.Shortened
variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} (S : P.Shortened F L h)

/-- Finite enumerations of the cells, generators and occurrences in the shortened model. -/
structure Indices where
  /-- The number of vertices in the shortened source. -/
  v : ℕ
  /-- The number of retained edges. -/
  e : ℕ
  /-- The number of oriented retained directions. -/
  d : ℕ
  /-- The number of retained generators. -/
  b : ℕ
  /-- The number of retained relator types. -/
  j : ℕ
  /-- The number of retained occurrence positions. -/
  r : ℕ
  /-- Enumerate the zero-cells of the shortened source. -/
  vert : Fin v ≃ RelCWComplex.cell S.src.carrier 0
  /-- Enumerate the original edges whose generator is retained. -/
  edge : Fin e ≃ {i : Fin m.edges // m.X.letter (m.X.label (i, true)) ∉ L}
  /-- Identify a direction index with an oriented retained generator index. -/
  dir : Fin d ≃ Fin b × Bool
  /-- Enumerate the original generators that survive. -/
  letter : Fin b ≃ {a : Fin m.letters // a ∉ L}
  /-- Enumerate the original relator types that survive. -/
  face : Fin j ≃ {a : Fin m.faces // a ∉ F}
  /-- Enumerate original occurrences whose relator and generator are both retained. -/
  position : Fin r ≃ {p : Fin m.positions //
    m.X.owner p ∉ F ∧ m.X.letter (m.W.start p) ∉ L}

theorem indices : Nonempty S.Indices := by
  let := S.sf
  let : Finite (RelCWComplex.cell S.src.carrier 0) :=
    RelCWComplex.FiniteType.finite_cell 0
  let B := {a : Fin m.letters // a ∉ L}
  let E := {i : Fin m.edges // m.X.letter (m.X.label (i, true)) ∉ L}
  let J := {a : Fin m.faces // a ∉ F}
  let R := {p : Fin m.positions // m.X.owner p ∉ F ∧ m.X.letter (m.W.start p) ∉ L}
  exact ⟨⟨_, _, _, _, _, _, (Finite.equivFin (RelCWComplex.cell S.src.carrier 0)).symm,
    (Finite.equivFin E).symm, (Finite.equivFin (Fin (Nat.card B) × Bool)).symm,
    (Finite.equivFin B).symm, (Finite.equivFin J).symm, (Finite.equivFin R).symm⟩⟩

namespace Indices
variable {S} (C : S.Indices)

/-- Index the graph of the shortened source by the shortened vertices and edges. -/
def graph : GraphIndex S.src (Fin C.v) (Fin C.e) :=
  ⟨C.vert, C.edge.trans (P.newEdges F L h)⟩

/-- The shortened relator index of the occurrence. -/
def owner (p : Fin C.r) : Fin C.j :=
  C.face.symm ⟨m.X.owner (C.position p).val, (C.position p).property.1⟩

theorem owner_eq (p : Fin C.r) :
    (C.face (C.owner p)).val = m.X.owner (C.position p).val :=
  congrArg Subtype.val (C.face.apply_symm_apply _)

/-- The original cyclic word filtered to its retained positions. -/
def old (j : Fin C.j) := (P.tgt.positions (C.face j).val).filter (keepPos m L)
/-- The original occurrence corresponding to the shortened position. -/
def pos (p : Fin C.r) := (C.position p).val

theorem mem (j : Fin C.j) (p : Fin m.positions) :
    p ∈ C.old j ↔ ∃ q, C.pos q = p ∧ C.owner q = j := by
  rw [old, List.mem_filter, P.tgt.owner, keepPos, decide_eq_true_eq]
  constructor
  · rintro ⟨ho, hl⟩
    obtain ⟨q, eq⟩ := C.position.surjective ⟨p, ho.symm ▸ (C.face j).property, hl⟩
    have e : (C.position q).val = p := congrArg Subtype.val eq
    exact ⟨q, e, C.face.injective (Subtype.ext ((C.owner_eq q).trans
      ((congrArg m.X.owner e).trans ho)))⟩
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨(C.owner_eq q).symm, (C.position q).property.2⟩

variable (short : ∀ j, j ∉ F → Deletion.shorten m.X L (P.tgt.presented.words j) ≠ [])

/-- The occurrence lists used to recover the shortened cyclic words. -/
def lists : OccurrenceList C.pos C.owner C.old :=
  Classical.choice (OccurrenceList.exists_list _ _ _
    (fun _ _ he => C.position.injective (Subtype.ext he)) C.mem
    (fun j => (P.tgt.unique (C.face j).val).filter _) (fun j => P.filtered_ne L _ (short _
      (C.face j).property)))

/-- The disk multiplicity of the original relator represented by a shortened index. -/
def k (j : Fin C.j) := m.X.k (C.face j).val

theorem bound (p : Fin C.r) (t : Fin (C.k (C.owner p))) :
    t.val < m.X.k (m.X.owner (C.pos p)) := by
  unfold pos
  rw [← C.owner_eq]
  exact t.isLt

/-- View the shortened graph and words as lifts of the original occurrences. -/
def table : PullWalk m S.src (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.b) (Fin C.j) (Fin C.r) where
  graph := C.graph
  dir := C.dir
  letter a := (C.letter a).val
  edge e := (C.edge e).val
  position := C.pos
  owner := C.owner
  k := C.k
  pos _ := m.pos _
  copy _ t := t.val
  old := C.old
  lists := C.lists short
  inj := fun _ _ he => C.letter.injective (Subtype.ext he)
  hit a := by
    let x : m.End := ((C.edge a.1).val, a.2)
    have hm : m.X.letter (m.X.label x) ∉ L := by
      rw [← m.edge_letter x]
      exact (C.edge a.1).property
    obtain ⟨i, hi⟩ := C.letter.surjective ⟨_, hm⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  bound := C.bound
  lift p t := by
    let x := m.disks.endAt (C.pos p) t.val
    have hm : m.X.letter (m.X.label (x.1, true)) ∉ L := by
      rw [m.edge_letter x, m.disks.labels _ _ (C.bound p t)]
      exact (C.position p).property.2
    obtain ⟨e, he⟩ := C.edge.surjective ⟨x.1, hm⟩
    exact ⟨e, congrArg Subtype.val he⟩
  path j i s := S.sourceHomeo ((S.disk _ (C.face j).property).lift i (Rose.square s 0))
  closed j i := congrArg S.sourceHomeo ((S.disk _ (C.face j).property).sides i 1 0 (.inr (.inl
    rfl)))
  follows j i p u v word t s time a eq := by
    have val := (S.disk _ (C.face j).property).bottom i p u v word t s time
    rw [← eq] at val
    exact (congrArg S.sourceHomeo val).trans
      (S.walk ((C.edge a.1).val, a.2) (C.edge a.1).property t).symm

end Indices
end Polygon.Shortened
end WhiteheadDirect.Model
