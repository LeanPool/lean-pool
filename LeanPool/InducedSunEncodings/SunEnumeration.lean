/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunFinite
public import LeanPool.InducedSunEncodings.SunHost
public import LeanPool.InducedSunEncodings.SunTraverse

/-!
# Exact enumeration of the expanded graph

Every number in the linear ranges of SunFinite has a preimage. Decode
the initial intervals as first edges or junctions. In the remaining
intervals the quotient by two gives a row-side pair, and the remainder
selects one of its two private coordinates. No choice of an inhabitant is
needed for an empty family of rows, variables or clauses.
-/

@[expose] public section
namespace SunEnumeration
open SunFormula SunSelection SunExpand SunFinite

variable {q r : Nat}

/-! ## The initial intervals and the two sides of each ban -/

/-- Decode a branch number into a variable choice, a clause position or a padding branch. -/
def branchAt (q r : Nat) (i : Fin (2 * q + 3 * r + 3)) : Branch q r :=
  if hx : i.val < 2 * q then
    if i.val % 2 = 0 then .varPath ⟨i.val / 2, by omega⟩ false
    else .varPath ⟨i.val / 2, by omega⟩ true
  else if hj : i.val < 2 * q + 3 * r then
    .clausePath ⟨(i.val - 2 * q) / 3, by omega⟩ ⟨(i.val - 2 * q) % 3, by omega⟩
  else
    .padding ⟨i.val - (2 * q + 3 * r), by omega⟩

theorem branchAt_spec (q r : Nat) (i : Fin (2 * q + 3 * r + 3)) :
    branchNo (branchAt q r i) = i.val := by
  unfold branchAt
  split
  · split
    · change 2 * (i.val / 2) = i.val
      omega
    · change 2 * (i.val / 2) + 1 = i.val
      omega
  · split
    · change 2 * q + 3 * ((i.val - 2 * q) / 3) + (i.val - 2 * q) % 3 = i.val
      omega
    · change 2 * q + 3 * r + (i.val - (2 * q + 3 * r)) = i.val
      omega

/-- Recover the ban row by halving the index and its side by testing parity. -/
def rowAt (q r : Nat) (i : Fin (2 * (q + 9 * r))) : Row q r × Side :=
  if i.val % 2 = 0 then (⟨i.val / 2, by have := bans_length q r; omega⟩, .left)
  else (⟨i.val / 2, by have := bans_length q r; omega⟩, .right)

theorem rowAt_spec (q r : Nat) (i : Fin (2 * (q + 9 * r))) :
    rowNo (rowAt q r i) = i.val := by
  unfold rowAt
  split
  · change 2 * (i.val / 2) = i.val
    omega
  · change 2 * (i.val / 2) + 1 = i.val
    omega

/-! ## Every row-side pair occupies its own rank on its branch -/

/-- The chosen row is uniquely determined by the owner and the number
of earlier occurrences. Different records with identical bans stay distinct. -/
theorem placement_of_rank (F : Formula q r) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) (a : Row q r × Side)
    (own : owner F a.1 a.2 = b) (rank : prior F b a.1.val = n / 2) :
    placement F b n hn = a := by
  let u := placement F b n hn
  have hu : owner F u.1 u.2 = b := (placement_spec F b n hn).1
  have hr : prior F b u.1.val = n / 2 := (placement_spec F b n hn).2
  have same : assigned F u.1 u.2 = assigned F a.1 a.2 := by
    change (⟨owner F u.1 u.2, 2 * prior F (owner F u.1 u.2) u.1.val + 1⟩ : Edge q r) =
      ⟨owner F a.1 a.2, 2 * prior F (owner F a.1 a.2) a.1.val + 1⟩
    rw [hu, own, hr, rank]
  obtain ⟨ht, hs⟩ := assigned_injective F same
  exact Prod.ext ht hs

/-- The same private address specifies an internal vertex and the
positive-coordinate edge whose origin is that vertex. -/
structure Address (F : Formula q r) where
  /-- The branch containing the internal vertex at this address. -/
  branch : Branch q r
  /-- The zero-based internal vertex index, one less than its coordinate along the branch. -/
  coord : Nat
  /-- The path coordinate one greater than the index lies strictly before the final junction. -/
  bound : coord + 1 < pathLength F branch

/-- The number of this address among all internal vertices, starting at zero. -/
def Address.number {F : Formula q r} (a : Address F) : Nat :=
  innerNo F a.branch a.coord a.bound

/-- The valid edge starting at the internal vertex specified by this address. -/
def Address.toEdge {F : Formula q r} (a : Address F) : RealEdge F :=
  ⟨⟨a.branch, a.coord + 1⟩, a.bound⟩

/-- The internal vertex specified by the branch and its local index. -/
def Address.toVertex {F : Formula q r} (a : Address F) : Vertex F :=
  .inner a.branch a.coord a.bound

/-- Choose one of the two private addresses for a specified side of a ban row. -/
def fromRow (F : Formula q r) (a : Row q r × Side) (j : Fin 2) : Address F :=
  ⟨owner F a.1 a.2, 2 * (slot F a.1 a.2).val + j.val, by
    have ht := (slot F a.1 a.2).isLt
    unfold pathLength
    omega⟩

theorem fromRow_spec (F : Formula q r) (a : Row q r × Side) (j : Fin 2) :
    (fromRow F a j).number = 2 * rowNo a + j.val := by
  let z := fromRow F a j
  have own : owner F a.1 a.2 = z.branch := rfl
  have coord : z.coord = 2 * prior F z.branch a.1.val + j.val := rfl
  have rank : prior F z.branch a.1.val = z.coord / 2 := by omega
  have pos := placement_of_rank F z.branch z.coord z.bound a own rank
  change 2 * rowNo (placement F z.branch z.coord z.bound) + z.coord % 2 =
    2 * rowNo a + j.val
  rw [pos]
  omega

/-- Decode a private address number into its branch and internal vertex index. -/
def innerAt (F : Formula q r) (i : Fin (4 * (q + 9 * r))) : Address F :=
  fromRow F (rowAt q r ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩

theorem innerAt_spec (F : Formula q r) (i : Fin (4 * (q + 9 * r))) :
    (innerAt F i).number = i.val := by
  unfold innerAt
  rw [fromRow_spec, rowAt_spec]
  change 2 * (i.val / 2) + i.val % 2 = i.val
  omega

/-! ## Computable inverse functions for the three graph codes -/

/-- Recover a valid edge from its number, decoding first edges separately. -/
def edgeAt (F : Formula q r) (i : Fin (6 * q + 39 * r + 3)) : RealEdge F :=
  if h : i.val < 2 * q + 3 * r + 3 then
    let b := branchAt q r ⟨i.val, h⟩
    ⟨⟨b, 0⟩, first_valid F b⟩
  else
    (innerAt F ⟨i.val - (2 * q + 3 * r + 3), by omega⟩).toEdge

theorem edgeCode_edgeAt (F : Formula q r) (i : Fin (6 * q + 39 * r + 3)) :
    edgeCode F (edgeAt F i) = i := by
  apply Fin.ext
  unfold edgeAt
  split
  · rename_i h
    exact branchAt_spec q r ⟨i.val, h⟩
  · let j : Fin (4 * (q + 9 * r)) := ⟨i.val - (2 * q + 3 * r + 3), by omega⟩
    change 2 * q + 3 * r + 3 + (innerAt F j).number = i.val
    rw [innerAt_spec]
    change 2 * q + 3 * r + 3 + (i.val - (2 * q + 3 * r + 3)) = i.val
    omega

theorem edgeAt_edgeCode (F : Formula q r) (a : RealEdge F) :
    edgeAt F (edgeCode F a) = a :=
  edgeCode_injective F _ _ (edgeCode_edgeAt F (edgeCode F a))

/-- Recover a junction or an internal vertex from its ring vertex number. -/
def vertexAt (F : Formula q r) (i : Fin (5 * q + 37 * r + 3)) : Vertex F :=
  if h : i.val < q + r + 3 then .joint ⟨i.val, h⟩
  else (innerAt F ⟨i.val - (q + r + 3), by omega⟩).toVertex

theorem vertexCode_vertexAt (F : Formula q r) (i : Fin (5 * q + 37 * r + 3)) :
    vertexCode F (vertexAt F i) = i := by
  apply Fin.ext
  unfold vertexAt
  split
  · rfl
  · let j : Fin (4 * (q + 9 * r)) := ⟨i.val - (q + r + 3), by omega⟩
    change q + r + 3 + (innerAt F j).number = i.val
    rw [innerAt_spec]
    change q + r + 3 + (i.val - (q + r + 3)) = i.val
    omega

theorem vertexAt_vertexCode (F : Formula q r) (v : Vertex F) :
    vertexAt F (vertexCode F v) = v :=
  vertexCode_injective F _ _ (vertexCode_vertexAt F (vertexCode F v))

/-- Recover a clique vertex or an edge label from its host index. -/
def hostAt (F : Formula q r) (i : Fin (11 * q + 76 * r + 6)) : Host F :=
  if h : i.val < 5 * q + 37 * r + 3 then .inl (vertexAt F ⟨i.val, h⟩)
  else .inr (edgeAt F ⟨i.val - (5 * q + 37 * r + 3), by omega⟩)

theorem hostCode_hostAt (F : Formula q r) (i : Fin (11 * q + 76 * r + 6)) :
    hostCode F (hostAt F i) = i := by
  apply Fin.ext
  unfold hostAt
  split
  · rename_i h
    change (vertexCode F (vertexAt F ⟨i.val, h⟩)).val = i.val
    rw [vertexCode_vertexAt]
  · let j : Fin (6 * q + 39 * r + 3) := ⟨i.val - (5 * q + 37 * r + 3), by omega⟩
    change 5 * q + 37 * r + 3 + (edgeCode F (edgeAt F j)).val = i.val
    rw [edgeCode_edgeAt]
    change 5 * q + 37 * r + 3 + (i.val - (5 * q + 37 * r + 3)) = i.val
    omega

theorem hostAt_hostCode (F : Formula q r) (v : Host F) :
    hostAt F (hostCode F v) = v :=
  hostCode_injective F _ _ (hostCode_hostAt F (hostCode F v))

/-! ## Lists in code order and exact cardinalities -/

/-- A computable bijection with an initial segment of the naturals. -/
structure Numbering (X : Type) (n : Nat) where
  /-- Assign each element of X a natural number strictly less than n. -/
  code : X → Fin n
  /-- Read the element of X at a given index. -/
  read : Fin n → X
  /-- Encoding the element read at any index returns that index. -/
  code_read : ∀ i, code (read i) = i
  /-- Reading the code of any element returns that element. -/
  read_code : ∀ x, read (code x) = x

namespace Numbering

variable {X : Type} {n : Nat}

/-- List the elements of X in increasing order of their codes. -/
def elements (g : Numbering X n) : List X := (List.finRange n).map g.read

theorem read_injective (g : Numbering X n) (i j : Fin n) (he : g.read i = g.read j) :
    i = j :=
  (g.code_read i).symm.trans ((congrArg g.code he).trans (g.code_read j))

theorem nodup (g : Numbering X n) : g.elements.Nodup :=
  SunTraverse.map_nodup g.read g.read_injective (List.finRange n) (List.nodup_finRange n)

theorem mem (g : Numbering X n) (x : X) : x ∈ g.elements :=
  List.mem_map.mpr ⟨g.code x, List.mem_finRange (g.code x), g.read_code x⟩

theorem length (g : Numbering X n) : g.elements.length = n := by
  rw [elements, List.length_map, List.length_finRange]

theorem codes (g : Numbering X n) : g.elements.map g.code = List.finRange n := by
  have aux (L : List (Fin n)) : (L.map g.read).map g.code = L := by
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.map_cons, List.map_cons, g.code_read, ih]
  exact aux (List.finRange n)

theorem count (g : Numbering X n) : SunHost.HasCount (fun _ : X => True) n :=
  ⟨g.read, g.read_injective, fun x =>
    ⟨fun _ => ⟨g.code x, g.read_code x⟩, fun _ => True.intro⟩⟩

/-- No other number can be the size of a complete duplicate-free listing. -/
theorem count_iff (g : Numbering X n) (m : Nat) :
    SunHost.HasCount (fun _ : X => True) m ↔ m = n := by
  constructor
  · rintro ⟨f, inj, cover⟩
    have nd := SunTraverse.map_nodup f inj (List.finRange m) (List.nodup_finRange m)
    have sub : (List.finRange m).map f ⊆ g.elements := by
      intro x _
      exact g.mem x
    have rev : g.elements ⊆ (List.finRange m).map f := by
      intro x _
      obtain ⟨i, hi⟩ := (cover x).mp True.intro
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩
    have h₁ := nd.length_le_of_subset sub
    have h₂ := g.nodup.length_le_of_subset rev
    rw [g.length, List.length_map, List.length_finRange] at h₁ h₂
    exact Nat.le_antisymm h₁ h₂
  · intro he
    subst m
    exact g.count

end Numbering

/-- The bijection between valid edges of the expanded ring and their finite indices. -/
def edgeNumbering (F : Formula q r) : Numbering (RealEdge F) (6 * q + 39 * r + 3) :=
  ⟨edgeCode F, edgeAt F, edgeCode_edgeAt F, edgeAt_edgeCode F⟩

/-- The bijection between vertices of the expanded ring and their finite indices. -/
def vertexNumbering (F : Formula q r) : Numbering (Vertex F) (5 * q + 37 * r + 3) :=
  ⟨vertexCode F, vertexAt F, vertexCode_vertexAt F, vertexAt_vertexCode F⟩

/-- The bijection between host vertices and their finite indices. -/
def hostNumbering (F : Formula q r) : Numbering (Host F) (11 * q + 76 * r + 6) :=
  ⟨hostCode F, hostAt F, hostCode_hostAt F, hostAt_hostCode F⟩

/-- List every valid ring edge exactly once in increasing code order. -/
def edges (F : Formula q r) : List (RealEdge F) := (edgeNumbering F).elements
/-- List every ring vertex exactly once in increasing code order. -/
def vertices (F : Formula q r) : List (Vertex F) := (vertexNumbering F).elements
/-- List every host vertex exactly once in increasing code order. -/
def nodes (F : Formula q r) : List (Host F) := (hostNumbering F).elements

theorem edges_exact (F : Formula q r) :
    (edges F).Nodup ∧ (∀ a, a ∈ edges F) ∧ (edges F).length = 6 * q + 39 * r + 3 :=
  ⟨(edgeNumbering F).nodup, (edgeNumbering F).mem, (edgeNumbering F).length⟩

theorem vertices_exact (F : Formula q r) :
    (vertices F).Nodup ∧ (∀ v, v ∈ vertices F) ∧ (vertices F).length = 5 * q + 37 * r + 3 :=
  ⟨(vertexNumbering F).nodup, (vertexNumbering F).mem, (vertexNumbering F).length⟩

theorem nodes_exact (F : Formula q r) :
    (nodes F).Nodup ∧ (∀ v, v ∈ nodes F) ∧ (nodes F).length = 11 * q + 76 * r + 6 :=
  ⟨(hostNumbering F).nodup, (hostNumbering F).mem, (hostNumbering F).length⟩

theorem exact_sizes (F : Formula q r) :
    SunHost.HasCount (fun _ : RealEdge F => True) (6 * q + 39 * r + 3) ∧
    SunHost.HasCount (fun _ : Vertex F => True) (5 * q + 37 * r + 3) ∧
    SunHost.HasCount (fun _ : Host F => True) (11 * q + 76 * r + 6) :=
  ⟨(edgeNumbering F).count, (vertexNumbering F).count, (hostNumbering F).count⟩

theorem host_count_iff (F : Formula q r) (m : Nat) :
    SunHost.HasCount (fun _ : Host F => True) m ↔ m = 11 * q + 76 * r + 6 :=
  (hostNumbering F).count_iff m

end SunEnumeration
