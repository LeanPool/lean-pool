/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OccurrenceList

/-!
# Numbering a realized plan by initial segments

Physical copies are never permuted within a face. The positions in
each list are reindexed in order, and vertices are recovered from the
actual endpoints of the numbered edges.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

attribute [local instance] Stage.internal

variable {V E L J R K : Type}
namespace Plan
variable {W : Plan V E L J R K}

/-- Finite enumerations of the terms of a plan by their cardinalities. -/
structure Index (W : Plan V E L J R K) where
  /-- The number of source vertices. -/
  v : ℕ
  /-- The number of source edges. -/
  e : ℕ
  /-- The number of target generators. -/
  l : ℕ
  /-- The number of oriented generator directions. -/
  d : ℕ
  /-- The number of relator types. -/
  j : ℕ
  /-- The number of refined occurrence positions. -/
  r : ℕ
  /-- The enumeration of the vertices. -/
  vert : Fin v ≃ V
  /-- The enumeration of the edges. -/
  edge : Fin e ≃ E
  /-- The enumeration of the generators. -/
  letter : Fin l ≃ L
  /-- The indexing of directions by a generator and an orientation. -/
  dir : Fin d ≃ Fin l × Bool
  /-- The enumeration of the relator types. -/
  face : Fin j ≃ J
  /-- The enumeration of the original occurrence positions. -/
  pos : Fin r ≃ R
  /-- Refined cyclic lists whose positions project to the old occurrences. -/
  lists : OccurrenceList pos (fun p => face.symm (W.owner (pos p))) (fun a => W.w (face a))

theorem index (W : Plan V E L J R K) [Finite V] [Finite E] [Finite L] [Finite J] [Finite R] :
    Nonempty W.Index := by
  let f := (Finite.equivFin J).symm
  let p := (Finite.equivFin R).symm
  have mem (j : Fin (Nat.card J)) (a : R) :
      a ∈ W.w (f j) ↔ ∃ q, p q = a ∧ f.symm (W.owner (p q)) = j := by
    rw [W.cycle.mem]
    constructor
    · intro h
      exact ⟨p.symm a, p.apply_symm_apply _, by rw [p.apply_symm_apply, h, f.symm_apply_apply]⟩
    · rintro ⟨q, rfl, h⟩
      exact f.symm_apply_eq.mp h
  have ne (j : J) : W.w j ≠ [] := by
    obtain ⟨x, hx⟩ := W.cycle.nonempty j
    exact List.ne_nil_of_mem ((W.cycle.mem _ _).mpr hx)
  obtain ⟨C⟩ := OccurrenceList.exists_list p _ _ p.injective mem (fun j => W.nodup _) (fun j =>
    ne _)
  exact ⟨⟨_, _, _, _, _, _, (Finite.equivFin V).symm, (Finite.equivFin E).symm,
    (Finite.equivFin L).symm, (Finite.equivFin (Fin (Nat.card L) × Bool)).symm, f, p, C⟩⟩

namespace Index

variable (C : W.Index) (S : W.Space.{u})

/-- Compose the finite graph indices with the corresponding CW cell indices. -/
def graph : GraphIndex S.A.stage (Fin C.v) (Fin C.e) :=
  ⟨C.vert.trans S.A.vertices, C.edge.trans S.A.edges⟩

/-- Read the multiplicity of each relator type through its finite index. -/
def k (j : Fin C.j) := W.k (C.face j)

/-- Enumerate the disks by a finite relator index and a copy index. -/
def cells : (Σ j : Fin C.j, Fin (C.k j)) ≃ K :=
  (Equiv.sigmaCongr C.face (fun _ => Equiv.refl _)).trans W.face

/-- To each relator copy, assign its corresponding source two-cell. -/
def faces := C.cells.trans S.A.faces

/-- Convert an oriented edge to its finite edge index with the same flag. -/
def decode (a : E × Bool) : Fin C.e × Bool := (C.edge.symm a.1, a.2)
/-- Encode an oriented generator as a direction index. -/
def name (a : L × Bool) : Fin C.d := C.dir.symm (C.letter.symm a.1, a.2)

theorem walk (a : E × Bool) (t : I) :
    (C.graph S).walk (C.decode a) t = (S.A.base (W.walk S.G a t)).val := by
  rcases a with ⟨e, _|_⟩ <;>
    simp only [GraphIndex.walk, graph, decode, Equiv.trans_apply, C.edge.apply_symm_apply]
  · exact S.A.path e (unitInterval.symm t)
  · exact S.A.path e t

theorem name_label_not (e : Fin C.e) (b : Bool) :
    C.name (W.label (C.edge e, !b)) =
      C.dir.symm ((C.dir (C.name (W.label (C.edge e, b)))).1,
        !(C.dir (C.name (W.label (C.edge e, b)))).2) := by
  simp only [name, W.consistent, Equiv.apply_symm_apply]

theorem name_label_ends (p : Fin C.r) (t : ℕ)
    (h : t < C.k (C.face.symm (W.owner (C.pos p)))) :
    C.name (W.label (C.edge (C.decode (W.ends (C.pos p) t)).1,
      (C.decode (W.ends (C.pos p) t)).2)) = C.name (W.start (C.pos p)) := by
  change t < W.k (C.face (C.face.symm _)) at h
  rw [C.face.apply_symm_apply] at h
  simp only [decode, Equiv.apply_symm_apply, Prod.mk.eta, W.reads _ _ h]

theorem chart_follows (j : Fin C.j) (k : Fin (C.k j)) (p : Fin C.r) (u v : List (Fin C.r))
    (word : C.lists.word j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((C.lists.word j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    S.A.disks.chart (C.cells ⟨j, k⟩) (Rose.square s 0) =
      (C.graph S).walk (C.decode (W.ends (C.pos p) k.val)) t := by
  rw [C.walk]
  apply S.bottom (C.face j) k (C.pos p) (u.map C.pos) (v.map C.pos) _ t s
  · simpa only [← C.lists.map j, List.length_map] using time
  · rw [← C.lists.map j, word, List.map_append, List.map_cons]

/-- Translate the plan's graph incidences and occurrence lists into the finite word-map data. -/
def table : WordMap S.A.stage (Fin C.v) (Fin C.e) (Fin C.d) (Fin C.l)
    (Fin C.j) (Fin C.r) where
  graph := C.graph S
  dir := C.dir
  label a := C.name (W.label (C.edge a.1, a.2))
  start p := C.name (W.start (C.pos p))
  owner p := C.face.symm (W.owner (C.pos p))
  k := C.k
  ends p t := C.decode (W.ends (C.pos p) t)
  word := C.lists.word
  cycle := C.lists.cycle
  consistent := C.name_label_not
  reads := C.name_label_ends
  path j k s := S.A.disks.chart (C.cells ⟨j, k⟩) (Rose.square s 0)
  closed _ _ := S.sides _ 1 0 (.inr (.inl rfl))
  follows := C.chart_follows S

variable (sc : ConnectedSpace S.A.stage.carrier) (e : E)

/-- Package the realized and indexed plan as a finite diagram model. -/
def model : Model.{u} where
  src := S.A.stage
  tgt := S.B.stage
  sf := S.A.finite
  sc := sc
  tf := S.B.finite
  f := S.f
  onto := S.onto
  dirs := C.d
  letters := C.l
  vertices := C.v
  edges := C.e
  faces := C.j
  positions := C.r
  X := (C.table S).diagram
  W := (C.table S).words
  back := (C.table S).back
  disks := (C.table S).disks
  pos j := W.pos (C.face j)
  incident _ := (C.graph S).onto S.A.finite sc (C.edge.symm e)
  vert := (C.graph S).vert

end Index
end Plan
end WhiteheadDirect
