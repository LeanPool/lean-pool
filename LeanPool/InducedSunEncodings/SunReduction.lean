/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunContract
public import LeanPool.InducedSunEncodings.SunTraverse
public import LeanPool.InducedSunEncodings.SunHost
public import LeanPool.InducedSunEncodings.SunFinite

/-!
# A finite weakly chordal host with one induced sun per satisfying assignment

The counted objects are predicates on the host vertices. The length, start,
direction and ordering of a witness are not part of the counted object.
The right summand consists only of real edges of the expanded ring.
-/

@[expose] public section
namespace SunReduction
open SunFormula SunSelection SunExpand

variable {q r k : Nat}

/-- A host label representing a valid edge of the expanded ring. -/
abbrev Label (F : Formula q r) := {a : Edge q r // Valid F a}
/-- A host vertex in the disjoint union of ring vertices and valid edge labels. -/
abbrev Node (F : Formula q r) := Vertex F ⊕ Label F

/-- A ring vertex is incident to the edge represented by the given label. -/
def inc (F : Formula q r) (e : Label F) : Vertex F → Prop := Inc F e.val
/-- The two labels represent edges paired by a forbidden branch record. -/
def conf (F : Formula q r) (e f : Label F) : Prop := Paired F e.val f.val
/-- Host edges join clique pairs, labels to their endpoints and labels paired by a ban. -/
def adj (F : Formula q r) : Node F → Node F → Prop := SunCycle.Adj (inc F) (conf F)

theorem capacity (F : Formula q r) : SunCycle.AtMostTwo (inc F) :=
  fun e => SunContract.capacity F e.val

theorem matching (F : Formula q r) : SunCycle.Matching (conf F) :=
  ⟨fun _ _ h => paired_symm F h, fun e => paired_irrefl F e.val,
    fun _ _ _ h g => Subtype.ext (paired_unique F h g)⟩

theorem simple (F : Formula q r) :
    (∀ x y, adj F x y → adj F y x) ∧ (∀ x, ¬ adj F x x) :=
  ⟨fun _ _ h => SunCycle.adj_symm (inc := inc F) (matching F) h,
    SunCycle.adj_irrefl (inc := inc F) (matching F)⟩

theorem weakly_chordal (F : Formula q r) : SunWeak.WeaklyChordal (adj F) :=
  (SunHost.host (capacity F) (matching F)).1

/-- The unordered set S induces a sun with at least three centers in the host. -/
def IsSun (F : Formula q r) (S : Node F → Prop) : Prop :=
  ∃ k, SunHost.SunSet (inc F) (conf F) k S

theorem isSun_iff (F : Formula q r) (S : Node F → Prop) :
    IsSun F S ↔ ∃ k, ∃ c t : Fin k → Node F, SunCycle.Sun (adj F) c t ∧
      S = SunHost.support c t := Iff.rfl

/-- The label represents an edge on a branch chosen by the given assignment. -/
def labelSet (F : Formula q r) (a : Assignment q) (e : Label F) : Prop :=
  modelEdges F a e.val

/-- Encode any assignment by the chosen edge labels together with all their endpoints. -/
def encode (F : Formula q r) (a : Assignment q) : Node F → Prop :=
  SunHost.expand (inc F) (labelSet F a)

/-- The first edge of the true branch always exists, including for variables
    which have no occurrences in the formula. -/
def probe (F : Formula q r) (j : Fin q) : Label F :=
  ⟨⟨.varPath j true, 0⟩, first_valid F _⟩

/-- The inverse uses a membership query, independent of any witness order. -/
noncomputable def decode (F : Formula q r) (S : Node F → Prop) : Assignment q := by
  classical
  exact fun j => decide (S (.inr (probe F j)))

theorem decode_true (F : Formula q r) (S : Node F → Prop) (j : Fin q) :
    decode F S j = true ↔ S (.inr (probe F j)) := by
  classical
  simp only [decode, decide_eq_true_eq]

/-- A computable inverse for a Boolean membership table. -/
def readAssignment (F : Formula q r) (table : Node F → Bool) : Assignment q :=
  fun j => table (.inr (probe F j))

theorem readAssignment_eq (F : Formula q r) (table : Node F → Bool) :
    readAssignment F table = decode F (fun v => table v = true) := by
  funext j
  exact (by decide : ∀ u v : Bool, (u = true ↔ v = true) → u = v) _ _
    (decode_true F (fun v => table v = true) j).symm

theorem probe_iff (F : Formula q r) (a : Assignment q) (j : Fin q) :
    encode F a (.inr (probe F j)) ↔ a j = true := by
  change Valid F ⟨.varPath j true, 0⟩ ∧ a j = true ↔ a j = true
  exact ⟨fun h => h.2, fun h => ⟨first_valid F _, h⟩⟩

theorem decode_encode (F : Formula q r) (a : Assignment q) :
    decode F (encode F a) = a := by
  funext j
  have flag := (decode_true F (encode F a) j).trans (probe_iff F a j)
  exact (by decide : ∀ u v : Bool, (u = true ↔ v = true) → u = v) _ _ flag

theorem encode_injective (F : Formula q r) {a b : Assignment q}
    (h : encode F a = encode F b) : a = b :=
  (decode_encode F a).symm.trans ((congrArg (decode F) h).trans (decode_encode F b))

/-! ## Lifting a traversal to valid labels -/

/-- The total length of the branches traversed for the given assignment. -/
def sunLength (F : Formula q r) (a : Assignment q) : Nat :=
  SunTraverse.total (SunTraverse.width F (SunTraverse.modelOrder F a))

/-- The valid edge label at position i in the traversal determined by the assignment. -/
def orderedLabel (F : Formula q r) (a : Assignment q) (i : Fin (sunLength F a)) : Label F :=
  ⟨SunTraverse.edge F (SunTraverse.modelOrder F a) i,
    SunTraverse.edge_valid F (SunTraverse.modelOrder F a) i⟩

theorem valid_image (F : Formula q r) (d : Fin k → Label F) (e : Label F) :
    SunHost.imageSet d e ↔ SunDegree.Used (fun i => (d i).val) e.val := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩

theorem cycle_of_model (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunHost.CycleSet (inc F) (conf F) (sunLength F a) (labelSet F a) := by
  have h := SunTraverse.model_compatible F a hs
  have ha := (selected_iff F a (canonical F a)).mpr ⟨hs, rfl⟩
  have hc := SunTraverse.order_circuit a (canonical F a) ha
  refine ⟨SunTraverse.point F (SunTraverse.modelOrder F a), orderedLabel F a,
    ⟨h.size, h.vertices, h.ends, h.avoids⟩, ?_⟩
  funext e
  apply propext
  rw [valid_image F (orderedLabel F a) e]
  exact SunTraverse.edge_support F hc e.val

theorem sun_of_model (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunHost.SunSet (inc F) (conf F) (sunLength F a) (encode F a) :=
  ((SunHost.unordered_bijection (capacity F) (matching F) (sunLength F a)).forward
    (labelSet F a) (cycle_of_model F a hs)).1

/-! ## Inverse on all induced suns, with no prior designation of centers -/

theorem model_of_sun (F : Formula q r) (S : Node F → Prop) (hs : IsSun F S) :
    ∃ a, Satisfies F a ∧ encode F a = S := by
  obtain ⟨⟨n, x, d, hc, labelsEq⟩, expandEq⟩ :=
    (SunHost.all_lengths_bijection (capacity F) (matching F)).backward S hs
  have raw := SunContract.valid_cycle (F := F) (x := x) (d := d) hc
  obtain ⟨a, sat, usedEq, _⟩ := SunContract.unique_model raw
  have eq : SunHost.labels S = labelSet F a := by
    rw [labelsEq]
    funext e
    apply propext
    rw [valid_image F d e]
    change SunDegree.Used (fun i => (d i).val) e.val ↔ modelEdges F a e.val
    rw [usedEq]
  exact ⟨a, sat, (congrArg (SunHost.expand (inc F)) eq.symm).trans expandEq⟩

theorem bijection (F : Formula q r) :
    SunHost.InverseOn (Satisfies F) (IsSun F) (encode F) (decode F) := by
  constructor
  · intro a hs
    exact ⟨⟨sunLength F a, sun_of_model F a hs⟩, decode_encode F a⟩
  · intro S hs
    obtain ⟨a, sat, eq⟩ := model_of_sun F S hs
    rw [← eq, decode_encode]
    exact ⟨sat, rfl⟩

theorem unique_sun (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    ∃ S, IsSun F S ∧ decode F S = a ∧
      ∀ T, IsSun F T → decode F T = a → T = S := by
  obtain ⟨sun, back⟩ := (bijection F).forward a hs
  refine ⟨encode F a, sun, back, ?_⟩
  intro T ht eq
  exact ((bijection F).backward T ht).2.symm.trans (congrArg (encode F) eq)

theorem unique_assignment (F : Formula q r) (S : Node F → Prop) (hs : IsSun F S) :
    ∃ a, Satisfies F a ∧ encode F a = S ∧ ∀ b, encode F b = S → b = a := by
  obtain ⟨sat, back⟩ := (bijection F).backward S hs
  exact ⟨decode F S, sat, back, fun b eq => encode_injective F (eq.trans back.symm)⟩

theorem count_iff (F : Formula q r) (n : Nat) :
    SunHost.HasCount (Satisfies F) n ↔ SunHost.HasCount (IsSun F) n :=
  (bijection F).count_iff n

/-! ## Finite cardinalities from explicit covering lists -/

/-- A covering list is sufficient. Predicate membership and equality need
    no decidability assumptions in this cardinality statement. -/
theorem count_of_cover {X : Type} (P : X → Prop) (L : List X)
    (cover : ∀ x, P x → x ∈ L) :
    ∃ n, n ≤ L.length ∧ SunHost.HasCount P n := by
  classical
  have trim : ∀ D : List X, ∃ U : List X,
      U.Nodup ∧ U.length ≤ D.length ∧ ∀ x, x ∈ U ↔ (x ∈ D ∧ P x) := by
    intro D
    induction D with
    | nil => exact ⟨[], by simp, Nat.le_refl _, by simp⟩
    | cons a D ih =>
      obtain ⟨U, nd, le, mem⟩ := ih
      by_cases add : P a ∧ a ∉ U
      · refine ⟨a :: U, List.nodup_cons.mpr ⟨add.2, nd⟩, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        intro x
        simp only [List.mem_cons, mem]
        constructor
        · rintro (rfl | ⟨hx, hp⟩)
          · exact ⟨.inl rfl, add.1⟩
          · exact ⟨.inr hx, hp⟩
        · rintro ⟨h | h, hp⟩
          · exact .inl h
          · exact .inr ⟨h, hp⟩
      · refine ⟨U, nd, ?_, ?_⟩
        · rw [List.length_cons]
          omega
        intro x
        constructor
        · intro hx
          obtain ⟨hd, hp⟩ := (mem x).mp hx
          exact ⟨List.mem_cons.mpr (.inr hd), hp⟩
        · rintro ⟨hx, hp⟩
          rcases List.mem_cons.mp hx with rfl | hd
          · exact Classical.byContradiction fun h => add ⟨hp, h⟩
          · exact (mem x).mpr ⟨hd, hp⟩
  obtain ⟨U, nd, le, mem⟩ := trim L
  let f : Fin U.length → X := fun i => U[i.val]'i.isLt
  refine ⟨U.length, le, ⟨f, ?_, ?_⟩⟩
  · intro i j he
    exact Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp nd i.val j.val i.isLt j.isLt he)
  · intro x
    constructor
    · intro hp
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ((mem x).mpr ⟨cover x hp, hp⟩)
      exact ⟨⟨i, hi⟩, eq⟩
    · rintro ⟨i, rfl⟩
      exact ((mem (f i)).mp (List.getElem_mem (l := U) i.isLt)).2

/-- List all false variable branches, then true branches, clause branches and padding. -/
def branches (q r : Nat) : List (Branch q r) :=
  ((List.finRange q).map (fun x => Branch.varPath (r := r) x false) ++
   (List.finRange q).map (fun x => Branch.varPath (r := r) x true)) ++
  ((List.finRange r).flatMap (fun j =>
      (List.finRange 3).map (Branch.clausePath (q := q) j)) ++
   (List.finRange 3).map (Branch.padding (q := q) (r := r)))

theorem branch_mem (b : Branch q r) : b ∈ branches q r := by
  simp only [branches, List.mem_append]
  cases b with
  | varPath x v =>
    cases v
    · exact .inl (.inl (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
    · exact .inl (.inr (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
  | clausePath j i =>
    exact .inr (.inl (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩))
  | padding k => exact .inr (.inr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

theorem branches_length (q r : Nat) : (branches q r).length = 2 * q + 3 * r + 3 := by
  have aux : ∀ D : List (Fin r),
      (D.flatMap (fun j => (List.finRange 3).map (Branch.clausePath (q := q) j))).length =
        3 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons j D ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        ih, List.length_cons]
      omega
  simp only [branches, List.length_append, List.length_map, aux, List.length_finRange]
  omega

/-- One row includes all real edge labels and all private internal vertices
    of the branch. Its two junctions are listed separately. -/
def row (F : Formula q r) (b : Branch q r) : List (Node F) :=
  (List.finRange (pathLength F b)).map
    (fun i => (.inr ⟨⟨b, i.val⟩, i.isLt⟩ : Node F)) ++
  (List.finRange (pathLength F b - 1)).map
    (fun i => (.inl (.inner b i.val (by have hi := i.isLt; omega)) : Node F))

/-- List junctions followed by the edge labels and internal vertices of each branch. -/
def nodes (F : Formula q r) : List (Node F) :=
  (List.finRange (q + r + 3)).map (fun i => (.inl (.joint i) : Node F)) ++
    (branches q r).flatMap (row F)

theorem node_mem (F : Formula q r) (v : Node F) : v ∈ nodes F := by
  unfold nodes
  cases v with
  | inl x =>
    cases x with
    | joint i =>
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    | inner b n hn =>
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b, branch_mem b, ?_⟩))
      unfold row
      let i : Fin (pathLength F b - 1) := ⟨n, by omega⟩
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  | inr e =>
    obtain ⟨⟨b, n⟩, hn⟩ := e
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b, branch_mem b, ?_⟩))
    unfold row
    let i : Fin (pathLength F b) := ⟨n, hn⟩
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

theorem row_bound (F : Formula q r) (b : Branch q r) :
    (row F b).length ≤ 4 * (q + 9 * r) + 1 := by
  simp only [row, List.length_append, List.length_map, List.length_finRange, pathLength]
  have h := degree_le F b
  omega

/-- An upper bound on the covering list length using one uniform bound per branch. -/
def coverBound (q r : Nat) : Nat :=
  q + r + 3 + (2 * q + 3 * r + 3) * (4 * (q + 9 * r) + 1)

theorem nodes_bound (F : Formula q r) : (nodes F).length ≤ coverBound q r := by
  have aux : ∀ D : List (Branch q r),
      (D.flatMap (row F)).length ≤ D.length * (4 * (q + 9 * r) + 1) := by
    intro D
    induction D with
    | nil => simp
    | cons b D ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.succ_mul D.length (4 * (q + 9 * r) + 1)]
      have h := row_bound F b
      omega
  have h := aux (branches q r)
  rw [branches_length] at h
  rw [nodes, List.length_append, List.length_map, List.length_finRange, coverBound]
  omega

/-- The linear bound on host order given by the size of the host code range. -/
def nodeBound (q r : Nat) : Nat := 11 * q + 76 * r + 6

/-- The injection into the row codes yields a linear bound on the actual
    vertex count, independent of how the covering list was generated. -/
theorem host_count_bound (F : Formula q r) (n : Nat)
    (h : SunHost.HasCount (fun _ : Node F => True) n) : n ≤ nodeBound q r := by
  obtain ⟨d, inj, _⟩ := h
  let code : Fin n → Fin (nodeBound q r) := fun i => SunFinite.hostCode F (d i)
  have uniq : ∀ i j, code i = code j → i = j :=
    fun i j eq => inj i j (SunFinite.hostCode_injective F (d i) (d j) eq)
  have nd := SunTraverse.map_nodup code uniq (List.finRange n) (List.nodup_finRange n)
  have sub : (List.finRange n).map code ⊆ List.finRange (nodeBound q r) := by
    intro i _
    exact List.mem_finRange i
  have le := nd.length_le_of_subset sub
  simpa only [List.length_map, List.length_finRange] using le

theorem finite_host (F : Formula q r) :
    ∃ n, n ≤ nodeBound q r ∧ SunHost.HasCount (fun _ : Node F => True) n := by
  obtain ⟨n, _, count⟩ := count_of_cover (fun _ : Node F => True) (nodes F)
    (fun v _ => node_mem F v)
  exact ⟨n, host_count_bound F n count, count⟩

/-! ## Existence of the common count -/

/-- Extend an assignment by one final Boolean value. This is used only for counting,
    independently of the construction of the host graph. -/
def appendBit (v : Bool) (a : Assignment q) (i : Fin (q + 1)) : Bool :=
  if h : i.val < q then a ⟨i.val, h⟩ else v

/-- List all Boolean assignments on q variables by successively appending a final bit. -/
def assignments : (q : Nat) → List (Assignment q)
  | 0 => [fun _ => false]
  | n + 1 => (assignments n).map (appendBit false) ++ (assignments n).map (appendBit true)

theorem assignments_length (q : Nat) : (assignments q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [assignments, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem assignment_mem : ∀ q, ∀ a : Assignment q, a ∈ assignments q := by
  intro q
  induction q with
  | zero =>
    intro a
    have eq : a = (fun _ => false) := by
      funext i
      exact Fin.elim0 i
    rw [assignments]
    exact List.mem_cons.mpr (.inl eq)
  | succ q ih =>
    intro a
    let b : Assignment q := fun i => a ⟨i.val, by omega⟩
    let v := a ⟨q, by omega⟩
    have eq : appendBit v b = a := by
      funext i
      unfold appendBit
      split
      · rfl
      · have last : i = (⟨q, by omega⟩ : Fin (q + 1)) := Fin.ext (by change i.val = q; omega)
        exact congrArg a last.symm
    rw [assignments]
    apply List.mem_append.mpr
    have flag := (by decide : ∀ x : Bool, x = false ∨ x = true) v
    rcases flag with h | h
    · rw [h] at eq
      exact .inl (List.mem_map.mpr ⟨b, ih b, eq⟩)
    · rw [h] at eq
      exact .inr (List.mem_map.mpr ⟨b, ih b, eq⟩)

theorem common_count (F : Formula q r) :
    ∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧ SunHost.HasCount (IsSun F) n := by
  obtain ⟨n, h, count⟩ := count_of_cover (Satisfies F) (assignments q)
    (fun a _ => assignment_mem q a)
  rw [assignments_length] at h
  exact ⟨n, h, count, (count_iff F n).mp count⟩

/-- The same finite host counts suns of every length together. -/
theorem reduction (F : Formula q r) :
    SunWeak.WeaklyChordal (adj F) ∧
    (∃ n, n ≤ nodeBound q r ∧ SunHost.HasCount (fun _ : Node F => True) n) ∧
    SunHost.InverseOn (Satisfies F) (IsSun F) (encode F) (decode F) ∧
    (∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧ SunHost.HasCount (IsSun F) n) :=
  ⟨weakly_chordal F, finite_host F, bijection F, common_count F⟩

end SunReduction
end
