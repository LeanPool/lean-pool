/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunEnumeration
public import LeanPool.InducedSunEncodings.SunReduction

/-!
# A Boolean graph on the exact interval of host indices

The clique is an initial interval. A mixed query decodes one base
vertex and one edge. A pair of edge labels can be tested by arithmetic
alone. Each ban row has four consecutive positive-coordinate edge
labels, and its conflict joins the first and third of these four.
The final counting predicate is stated directly on the Boolean graph.
-/

@[expose] public section
namespace SunAdjacency
open SunFormula SunSelection SunExpand SunFinite SunEnumeration

variable {q r : Nat}

/-- The finite index type for all vertices of the numbered host. -/
abbrev Index (q r : Nat) := Fin (11 * q + 76 * r + 6)

/-! ## Incidence at junctions and at private vertices -/

/-- Test incidence of an edge coordinate with a junction or a private internal vertex. -/
def touch (F : Formula q r) (e : Edge q r) : Vertex F → Bool
  | .joint i => decide ((e.start = 0 ∧ SunRing.segment e.branch = i) ∨
      (e.start + 1 = pathLength F e.branch ∧ SunRing.step (SunRing.segment e.branch) = i))
  | .inner b n _ => decide (e.branch = b ∧ (e.start = n ∨ e.start = n + 1))

theorem touch_iff (F : Formula q r) (e : Edge q r) (v : Vertex F) :
    touch F e v = true ↔ Inc F e v := by
  cases v with
  | joint i => simp only [touch, decide_eq_true_eq, Inc]
  | inner b n hn =>
    simp only [touch, decide_eq_true_eq, Inc]
    constructor
    · rintro ⟨hb, hs | hs⟩
      · left
        cases e with
        | mk c m =>
          change c = b at hb
          change m = n at hs
          rw [hb, hs]
      · right
        cases e with
        | mk c m =>
          change c = b at hb
          change m = n + 1 at hs
          rw [hb, hs]
    · rintro (rfl | rfl)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩

/-! ## Direct matching test on numeric edge identifiers -/

/-- Start of the possibly empty block of positive-coordinate edge labels. -/
def offset (q r : Nat) := 5 * q + 37 * r + 3 + (2 * q + 3 * r + 3)

/-- The valid edge assigned to the given side of a ban row for the conflict matching. -/
def marked (F : Formula q r) (t : Row q r) (s : Side) : RealEdge F :=
  ⟨assigned F t s, assigned_valid F t s⟩

theorem marked_code (F : Formula q r) (t : Row q r) (s : Side) :
    (hostCode F (.inr (marked F t s))).val = offset q r + 2 * rowNo (t, s) := by
  let z : Fin 2 := ⟨0, by decide⟩
  change 5 * q + 37 * r + 3 + (2 * q + 3 * r + 3 + (fromRow F (t, s) z).number) =
    offset q r + 2 * rowNo (t, s)
  rw [fromRow_spec]
  have hz : z.val = 0 := rfl
  unfold offset
  omega

theorem marked_iff (F : Formula q r) (i : Index q r) (t : Row q r) (s : Side) :
    hostAt F i = .inr (marked F t s) ↔ i.val = offset q r + 2 * rowNo (t, s) := by
  rw [← marked_code F t s]
  constructor
  · intro he
    rw [← he, hostCode_hostAt]
  · intro he
    apply hostCode_injective F
    rw [hostCode_hostAt]
    exact Fin.ext he

/-- One orientation of a matching edge. The lower bound prevents
truncated subtraction from accepting any of the first-edge labels. -/
def leftToRight (i j : Index q r) : Bool :=
  decide (offset q r ≤ i.val ∧ (i.val - offset q r) % 4 = 0 ∧ j.val = i.val + 2)

theorem leftToRight_iff (F : Formula q r) (i j : Index q r) :
    leftToRight i j = true ↔
    ∃ t : Row q r, hostAt F i = .inr (marked F t .left) ∧
      hostAt F j = .inr (marked F t .right) := by
  simp only [leftToRight, decide_eq_true_eq, marked_iff, rowNo]
  unfold offset
  constructor
  · rintro ⟨lo, hrem, hstep⟩
    let t : Row q r := ⟨(i.val - (5 * q + 37 * r + 3 + (2 * q + 3 * r + 3))) / 4, by
      have hl := bans_length q r
      have hj := j.isLt
      omega⟩
    have ht : t.val = (i.val - (5 * q + 37 * r + 3 + (2 * q + 3 * r + 3))) / 4 := rfl
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, hi, hj⟩
    exact ⟨by omega, by omega, by omega⟩

theorem pair_iff (F : Formula q r) (i j : Index q r) (e f : RealEdge F)
    (hi : hostAt F i = .inr e) (hj : hostAt F j = .inr f) :
    (leftToRight i j || leftToRight j i) = true ↔
      SunReduction.adj F (hostAt F i) (hostAt F j) := by
  rw [Bool.or_eq_true, leftToRight_iff F i j, leftToRight_iff F j i, hi, hj]
  constructor
  · rintro (⟨t, he, hf⟩ | ⟨t, hf, he⟩)
    · exact ⟨t, .left, congrArg Subtype.val (Sum.inr.inj he),
        congrArg Subtype.val (Sum.inr.inj hf)⟩
    · exact ⟨t, .right, congrArg Subtype.val (Sum.inr.inj he),
        congrArg Subtype.val (Sum.inr.inj hf)⟩
  · intro h
    change Paired F e.val f.val at h
    obtain ⟨t, s, he, hf⟩ := h
    cases s
    · exact Or.inl ⟨t, congrArg Sum.inr (Subtype.ext he), congrArg Sum.inr (Subtype.ext hf)⟩
    · exact Or.inr ⟨t, congrArg Sum.inr (Subtype.ext hf), congrArg Sum.inr (Subtype.ext he)⟩

/-! ## An executable graph on exactly the host indices -/

/-- Test adjacency of two host indices by clique membership, incidence or the matching rule. -/
def query (F : Formula q r) (i j : Index q r) : Bool :=
  if hi : i.val < 5 * q + 37 * r + 3 then
    if hj : j.val < 5 * q + 37 * r + 3 then decide (i ≠ j)
    else touch F (edgeAt F ⟨j.val - (5 * q + 37 * r + 3), by omega⟩).val
      (vertexAt F ⟨i.val, hi⟩)
  else
    if hj : j.val < 5 * q + 37 * r + 3 then
      touch F (edgeAt F ⟨i.val - (5 * q + 37 * r + 3), by omega⟩).val (vertexAt F ⟨j.val, hj⟩)
    else leftToRight i j || leftToRight j i

/-- Two host indices are adjacent exactly when the Boolean query returns true. -/
def Adj (F : Formula q r) (i j : Index q r) : Prop := query F i j = true

theorem distinct_iff (F : Formula q r) (i j : Index q r) :
    i ≠ j ↔ hostAt F i ≠ hostAt F j :=
  ⟨fun h e => h ((hostNumbering F).read_injective i j e),
   fun h e => h (congrArg (hostAt F) e)⟩

theorem query_spec (F : Formula q r) (i j : Index q r) :
    query F i j = true ↔ SunReduction.adj F (hostAt F i) (hostAt F j) := by
  by_cases hi : i.val < 5 * q + 37 * r + 3
  · by_cases hj : j.val < 5 * q + 37 * r + 3
    · rw [query, dite_eq_left hi, dite_eq_left hj, decide_eq_true_eq, distinct_iff F]
      simp only [hostAt, dite_eq_left hi, dite_eq_left hj]
      exact ⟨fun h e => h (congrArg Sum.inl e), fun h e => h (Sum.inl.inj e)⟩
    · simp only [query, hostAt, dite_eq_left hi, dite_eq_right hj]
      exact touch_iff F _ _
  · by_cases hj : j.val < 5 * q + 37 * r + 3
    · simp only [query, hostAt, dite_eq_right hi, dite_eq_left hj]
      exact touch_iff F _ _
    · rw [query, dite_eq_right hi, dite_eq_right hj]
      exact pair_iff F i j
        (edgeAt F ⟨i.val - (5 * q + 37 * r + 3), by omega⟩)
        (edgeAt F ⟨j.val - (5 * q + 37 * r + 3), by omega⟩)
        (by simp only [hostAt, dite_eq_right hi]) (by simp only [hostAt, dite_eq_right hj])

theorem query_code (F : Formula q r) (x y : SunReduction.Node F) :
    Adj F (hostCode F x) (hostCode F y) ↔ SunReduction.adj F x y := by
  rw [Adj, query_spec, hostAt_hostCode, hostAt_hostCode]

theorem cliqueMatching (F : Formula q r) :
    SunWeak.CliqueMatching (Adj F) (fun i => SunHost.InClique (hostAt F i)) := by
  have h := SunHost.cliqueMatching (SunReduction.inc F) (SunReduction.matching F)
  constructor
  · intro i j hij
    exact (query_spec F j i).mpr (h.symm _ _ ((query_spec F i j).mp hij))
  · intro i hii
    exact h.irrefl _ ((query_spec F i i).mp hii)
  · intro i j ci cj ne
    exact (query_spec F i j).mpr (h.clique _ _ ci cj ((distinct_iff F i j).mp ne))
  · intro i j l ci cj cl hij hil
    have eq := h.matching _ _ _ ci cj cl ((query_spec F i j).mp hij) ((query_spec F i l).mp hil)
    exact (hostNumbering F).read_injective j l eq

theorem query_symmetric (F : Formula q r) (i j : Index q r) :
    query F i j = query F j i := by
  have h := cliqueMatching F
  exact (by decide : ∀ x y : Bool, (x = true ↔ y = true) → x = y) _ _
    ⟨h.symm i j, h.symm j i⟩

theorem query_diagonal (F : Formula q r) (i : Index q r) : query F i i = false := by
  cases hi : query F i i with
  | false => rfl
  | true => exact False.elim ((cliqueMatching F).irrefl i hi)

theorem weakly_chordal (F : Formula q r) : SunWeak.WeaklyChordal (Adj F) :=
  (cliqueMatching F).weaklyChordal

/-! ## Counting unordered sets in the graph of the Boolean function -/

/-- Neither an order of the tips and centers nor a choice of length
is included in an element of the counted family. -/
def SunFamily {X : Type} (R : X → X → Prop) (S : X → Prop) : Prop :=
  ∃ k : Nat, ∃ c t : Fin k → X, SunCycle.Sun R c t ∧ S = SunHost.support c t

/-- An unordered index set induces a sun in the graph defined by the Boolean query. -/
def IsSun (F : Formula q r) : (Index q r → Prop) → Prop := SunFamily (Adj F)

private theorem image_iff {X Y : Type} {k : Nat} (f : X → Y) (g : Y → X)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (u : Fin k → X) (y : Y) :
    SunHost.imageSet u (g y) ↔ SunHost.imageSet (fun i => f (u i)) y := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (congrArg f hi).trans (fg y)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (gf (u i)).symm.trans (congrArg g hi)⟩

theorem map_sun {X Y : Type} (R : X → X → Prop) (T : Y → Y → Prop)
    (f : X → Y) (g : Y → X) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (ha : ∀ x z, R x z ↔ T (f x) (f z)) (S : X → Prop) (hs : SunFamily R S) :
    SunFamily T (fun y => S (g y)) := by
  have inj (x z : X) (he : f x = f z) : x = z :=
    (gf x).symm.trans ((congrArg g he).trans (gf z))
  obtain ⟨k, c, t, h, rfl⟩ := hs
  refine ⟨k, fun i => f (c i), fun i => f (t i), ?_, ?_⟩
  · exact ⟨h.size,
      fun i j he => h.centers i j (inj _ _ he),
      fun i j he => h.tips i j (inj _ _ he),
      fun i j he => h.separate i j (inj _ _ he),
      fun i j ne => (ha _ _).mp (h.clique i j ne),
      fun i j ne he => h.independent i j ne ((ha _ _).mpr he),
      fun i j => (ha (t i) (c j)).symm.trans (h.cross i j)⟩
  · funext y
    exact propext (or_congr (image_iff f g gf fg c y) (image_iff f g gf fg t y))

/-- Represent a host vertex set on indices by decoding each index before testing membership. -/
def toIndices (F : Formula q r) (S : SunReduction.Node F → Prop) (i : Index q r) : Prop :=
  S (hostAt F i)

/-- Represent an index set on host vertices by testing each vertex code for membership. -/
def toNodes (F : Formula q r) (T : Index q r → Prop) (x : SunReduction.Node F) : Prop :=
  T (hostCode F x)

theorem toNodes_toIndices (F : Formula q r) (S : SunReduction.Node F → Prop) :
    toNodes F (toIndices F S) = S := by
  funext x
  rw [toNodes, toIndices, hostAt_hostCode]

theorem toIndices_toNodes (F : Formula q r) (T : Index q r → Prop) :
    toIndices F (toNodes F T) = T := by
  funext i
  rw [toIndices, toNodes, hostCode_hostAt]

theorem renumbering (F : Formula q r) :
    SunHost.InverseOn (SunReduction.IsSun F) (IsSun F) (toIndices F) (toNodes F) := by
  constructor
  · intro S hs
    exact ⟨map_sun (SunReduction.adj F) (Adj F) (hostCode F) (hostAt F)
        (hostAt_hostCode F) (hostCode_hostAt F) (fun x y => (query_code F x y).symm) S hs,
      toNodes_toIndices F S⟩
  · intro T ht
    exact ⟨map_sun (Adj F) (SunReduction.adj F) (hostAt F) (hostCode F)
        (hostCode_hostAt F) (hostAt_hostCode F) (query_spec F) T ht,
      toIndices_toNodes F T⟩

theorem count_iff (F : Formula q r) (n : Nat) :
    SunHost.HasCount (Satisfies F) n ↔ SunHost.HasCount (IsSun F) n :=
  (SunReduction.count_iff F n).trans ((renumbering F).count_iff n)

theorem reduction (F : Formula q r) :
    SunWeak.WeaklyChordal (Adj F) ∧
    (∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧ SunHost.HasCount (IsSun F) n) := by
  obtain ⟨n, bound, count, _⟩ := SunReduction.common_count F
  exact ⟨weakly_chordal F, n, bound, count, (count_iff F n).mp count⟩

/-- Read an assignment directly from any supplied Boolean membership table. -/
def readAssignment (F : Formula q r) (table : Index q r → Bool) : Assignment q :=
  fun j => table (hostCode F (.inr (SunReduction.probe F j)))

theorem readAssignment_spec (F : Formula q r) (table : Index q r → Bool) (a : Assignment q)
    (h : ∀ i, table i = true ↔ toIndices F (SunReduction.encode F a) i) :
    readAssignment F table = a := by
  funext j
  have p := h (hostCode F (.inr (SunReduction.probe F j)))
  rw [toIndices, hostAt_hostCode, SunReduction.probe_iff] at p
  exact (by decide : ∀ x y : Bool, (x = true ↔ y = true) → x = y) _ _ p

/-! ## Executable examples -/

/-- The Boolean adjacency matrix with rows and columns in increasing host index order. -/
def matrix (F : Formula q r) : List (List Bool) :=
  let ids := List.finRange (11 * q + 76 * r + 6)
  ids.map fun i => ids.map (query F i)

theorem matrix_shape (F : Formula q r) :
    (matrix F).length = 11 * q + 76 * r + 6 ∧
      ∀ row ∈ matrix F, row.length = 11 * q + 76 * r + 6 := by
  constructor
  · simp only [matrix, List.length_map, List.length_finRange]
  · intro row hr
    unfold matrix at hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    rw [List.length_map, List.length_finRange]

/-- The three padding segments alone give a 3-sun. Rows 3, 4 and 5
are incident to the pairs 01, 12 and 20, respectively. -/
def emptyFormula : Formula 0 0 := fun j => Fin.elim0 j

theorem empty_matrix : matrix emptyFormula =
    [[false, true, true, true, false, true], [true, false, true, true, true, false],
     [true, true, false, false, true, true], [true, true, false, false, false, false],
     [false, true, true, false, false, false], [true, false, true, false, false, false]] := by
  rfl

/-- The only ban has matching edge 13--15. Indices 14 and 16
are the other two labels of this row and are not paired. -/
def oneVariable : Formula 1 0 := fun j => Fin.elim0 j

theorem one_queries :
      [query oneVariable 13 15, query oneVariable 15 13, query oneVariable 14 16,
       query oneVariable 8 10, query oneVariable 4 4, query oneVariable 0 8,
       query oneVariable 8 4] = [true, true, false, false, false, true, true] := by
  rfl

end SunAdjacency
end
