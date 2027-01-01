/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Coordinates
public import LeanPool.FourTranslations.Reassembly
public import Mathlib.Data.List.Sort

/-! # Checking an indexed mesh

To account for T-junctions we may add zero-area triples. The directed edges, including the reversed
rim, must then form the same multiset when reversed. Checking the edges by their first vertex
keeps each permutation check small enough for kernel reduction.
-/

@[expose] public section

namespace FourTranslations.Cert

/-- An ordered pair of vertex indices, recording the direction of a mesh edge. -/
abbrev Edge := ℕ × ℕ

/-- Three cyclically ordered vertex indices of a mesh triangle. -/
structure Tri where
  /-- The first vertex index. -/
  i : ℕ
  /-- The second vertex index. -/
  j : ℕ
  /-- The third vertex index. -/
  k : ℕ

/-- The three directed edges in the specified cyclic order. -/
def Tri.edges (t : Tri) : List Edge := [(t.i, t.j), (t.j, t.k), (t.k, t.i)]

/-- Exact point coordinates, a polygon rim, and flat correction triangles. -/
structure Mesh where
  /-- The table of scaled exact points. -/
  points : List Point
  /-- The cyclic list of boundary indices with its closing vertex. -/
  rim : List ℕ
  /-- The zero-area triangles used to balance edges at subdivisions. -/
  flats : List Tri

namespace Mesh

/-- Look up a mesh vertex in the exact point table. -/
def point (m : Mesh) (i : ℕ) := m.points.getD i default

/-- Compute the oriented determinant of the triangle using the stored points. -/
def det (m : Mesh) (t : Tri) := Point.det (m.point t.i) (m.point t.j) (m.point t.k)

/-- Look up a vertex index along the mesh boundary. -/
def atRim (m : Mesh) (i : ℕ) := m.rim.getD i 0

/-- The list of consecutively oriented rim edges. -/
def border (m : Mesh) (n : ℕ) : List Edge :=
  (List.range n).map fun i => (m.atRim i, m.atRim (i + 1))

/-- The triangle edges plus flat corrections and the oppositely oriented rim. -/
def chain (m : Mesh) (n : ℕ) (tri : List Tri) : List Edge :=
  tri.flatMap Tri.edges ++ m.flats.flatMap Tri.edges ++ (m.border n).map Prod.swap

/-- Check that reversing the directed edges preserves their multiplicities. -/
def paired (edges : List Edge) : Bool :=
  let reversed := edges.map Prod.swap
  let vertices := ((edges ++ reversed).map Prod.fst).eraseDups
  vertices.all fun vertex =>
    (edges.filter fun edge => edge.1 == vertex).isPerm
      (reversed.filter fun edge => edge.1 == vertex)

/-- Check that each correction triangle has zero determinant. -/
def flat (m : Mesh) := m.flats.all fun t => (m.det t).zero

noncomputable section

/-- Evaluate the exact point indexed by a mesh vertex. -/
def loc (m : Mesh) (i : ℕ) := (m.point i).loc

/-- Apply a chain test to the endpoints of an indexed edge. -/
def value (m : Mesh) (w : ChainTest) (e : Edge) := w.edge (m.loc e.1) (m.loc e.2)

/-- Sum a chain test over the three edges of an indexed triangle. -/
def eval (m : Mesh) (w : ChainTest) (t : Tri) :=
  w.edge (m.loc t.i) (m.loc t.j) + w.edge (m.loc t.j) (m.loc t.k) +
  w.edge (m.loc t.k) (m.loc t.i)

/-- The stored rim vertices agree with the regular polygon vertices, including closure. -/
def IsRim (m : Mesh) (n : ℕ) (o r : ℂ) :=
  ∀ i ≤ n, m.loc (m.atRim i) = vertex n o r i

variable (m : Mesh) (w : ChainTest)

theorem reverse_sum (l : List Edge) :
    ((l.map Prod.swap).map (m.value w)).sum = -(l.map (m.value w)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [show m.value w e.swap = -m.value w e from w.flip _ _]; abel

private theorem paired_perm {edges : List Edge} (h : paired edges = true) :
    edges.Perm (edges.map Prod.swap) := by
  apply List.perm_iff_count.mpr
  intro edge
  by_cases present : edge ∈ edges ++ edges.map Prod.swap
  · have vertex_present : edge.1 ∈ ((edges ++ edges.map Prod.swap).map Prod.fst).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨edge, present, rfl⟩)
    have row := List.all_eq_true.mp h edge.1 vertex_present
    have count := List.perm_iff_count.mp (List.isPerm_iff.mp row) edge
    simpa only [List.count_filter (a := edge) (p := fun e : Edge => e.1 == edge.1)
      (by simp)] using count
  · have left : edge ∉ edges := fun he => present (List.mem_append_left _ he)
    have right : edge ∉ edges.map Prod.swap := fun he => present (List.mem_append_right _ he)
    rw [List.count_eq_zero_of_not_mem left, List.count_eq_zero_of_not_mem right]

theorem paired_zero {l : List Edge} (h : paired l = true) : (l.map (m.value w)).sum = 0 := by
  have g := ((paired_perm h).map (m.value w)).sum_eq
  rw [m.reverse_sum w] at g
  omega

theorem flatMap_sum (tri : List Tri) :
    ((tri.flatMap Tri.edges).map (m.value w)).sum = (tri.map (m.eval w)).sum := by
  induction tri with
  | nil => rfl
  | cons a l h =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, h]
    simp [Tri.edges, value, eval, add_assoc]

theorem flat_sum (h : m.flat = true) : (m.flats.map (m.eval w)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have p : turn (m.loc t.i) (m.loc t.j) (m.loc t.k) = 0 :=
    Point.collinear (List.all_eq_true.mp h _ ht)
  rw [eval, w.split _ _ _ p, w.flip, neg_add_cancel]

theorem border_sum {n : ℕ} {o r : ℂ} (h : m.IsRim n o r) :
    ((m.border n).map (m.value w)).sum = w.rim n o r := by
  have e : (List.range n).toFinset = Finset.range n := by ext; simp
  rw [border, List.map_map,← List.sum_toFinset _ List.nodup_range, e]
  apply Finset.sum_congr rfl
  intro i hi
  have l := Finset.mem_range.mp hi
  simp only [Function.comp_apply, value, h i l.le, h (i + 1) l]

theorem boundary {n : ℕ} {o r : ℂ} {tri : List Tri} (h : m.IsRim n o r)
    (z : m.flat = true) (p : paired (m.chain n tri) = true) :
    (tri.map (m.eval w)).sum = w.rim n o r := by
  have a := m.paired_zero w p
  rw [chain, List.map_append, List.sum_append, List.map_append, List.sum_append,
    flatMap_sum, flatMap_sum, flat_sum _ _ z, reverse_sum, border_sum _ _ h] at a
  omega

end
end Mesh

/-- One positive triangle seen on both boards. -/
structure Match where
  /-- The source triangle before translation. -/
  src : Tri
  /-- The destination triangle after translation. -/
  dst : Tri

/-- A collection of matched triangles sharing one translation vector. -/
structure Batch where
  /-- The exact translation vector common to the batch. -/
  v : Point
  /-- The source and destination triangle pairs in the batch. -/
  pairs : List Match

namespace Batch

/-- Check positive source determinants and exact translated triangle coordinates. -/
def valid (b : Batch) (m n : Mesh) :=
  b.pairs.all fun p => (m.det p.src).positive &&
    decide ((m.point p.src.i).plus b.v = n.point p.dst.i) &&
    decide ((m.point p.src.j).plus b.v = n.point p.dst.j) &&
    decide ((m.point p.src.k).plus b.v = n.point p.dst.k)

noncomputable section

variable {m n : Mesh} {b : Batch}

private theorem facts (h : b.valid m n = true) (a : {p // p ∈ b.pairs}) :
    0 < turn (m.loc a.val.src.i) (m.loc a.val.src.j) (m.loc a.val.src.k) ∧
    m.loc a.val.src.i + b.v.loc = n.loc a.val.dst.i ∧
    m.loc a.val.src.j + b.v.loc = n.loc a.val.dst.j ∧
    m.loc a.val.src.k + b.v.loc = n.loc a.val.dst.k := by
  have g := List.all_eq_true.mp h _ a.property
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  refine ⟨Point.pos g.1.1.1, ?_⟩
  simp only [Mesh.loc,← Point.loc_plus, g.1.1.2, g.1.2, g.2, and_self]

attribute [local irreducible] valid Mesh.loc

/-- The positively oriented source faces certified by a valid batch. -/
def faces (h : b.valid m n = true) : List Face :=
  b.pairs.attach.map fun (a : {p // p ∈ b.pairs}) =>
    ⟨m.loc a.val.src.i, m.loc a.val.src.j, m.loc a.val.src.k,
      by exact (facts (m := m) (n := n) (b := b) h a).1⟩

theorem faces_ne (h : b.valid m n = true) (e : b.pairs ≠ []) : faces (m := m) (n := n) (b := b) h
  ≠ [] := by
  simp [faces, e]

theorem source_sum (h : b.valid m n = true) (w : ChainTest) :
    w.total (faces (m := m) (n := n) (b := b) h) = ((b.pairs.map Match.src).map (m.eval w)).sum :=
      by
  rw [ChainTest.total, faces, List.map_map, List.map_map]
  exact congrArg List.sum (List.attach_map_val (f := m.eval w ∘ Match.src) (l := b.pairs))

theorem dest_sum (h : b.valid m n = true) (w : ChainTest) :
    w.total ((faces (m := m) (n := n) (b := b) h).map (Face.move b.v.loc)) =
    ((b.pairs.map Match.dst).map (n.eval w)).sum := by
  rw [ChainTest.total, faces, List.map_map, List.map_map, List.map_map,
    ← List.attach_map_val (f := n.eval w ∘ Match.dst)]
  congr 1
  apply List.map_congr_left
  intro a _
  obtain ⟨_, u, v, z⟩ := facts (m := m) (n := n) (b := b) h a
  simp only [Function.comp_apply, ChainTest.face, Face.move, u, v, z, Mesh.eval]

end
end Batch

end FourTranslations.Cert
