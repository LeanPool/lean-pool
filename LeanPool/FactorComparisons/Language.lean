/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.TraceWords
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Counting words of distinct table labels

Count words of table labels by partitioning the possible successor nodes according to their
first label. Group membership is existential, so multiple graph edges with the same label do
not multiply the count.
-/

@[expose] public section

namespace MarkerExact
open FactorBound (Query)

/-- All sequences of output tables read along paths from the given block. -/
def language (k : ℕ) (qs : List ℕ) (U : List Node) : Set (List (List Bool)) :=
  {ys | ∃ t ∈ U, ∃ ws : List Node,
    route k t ws ∧ ws.length = qs.length ∧ spell qs ws = ys}

/-- Count distinct output words as an integer. -/
noncomputable def cost (k : ℕ) (qs : List ℕ) (U : List Node) : ℤ :=
  (Nat.card (language k qs U) : ℤ)

private theorem finite_nodes : Finite Node := by
  let : Finite Track := by
    apply Finite.of_injective (fun t : Track => (t.zero, t.carry, t.hit, t.near))
    rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    simp
  apply Finite.of_injective (fun t : Node => (t.future, t.equal, t.left, t.right))
  rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
  simp

private lemma nil_subset (k : ℕ) (U : List Node) : language k [] U ⊆ {[]} := by
  rintro _ ⟨_, _, ws, _, len, rfl⟩
  have : ws = [] := List.eq_nil_of_length_eq_zero len
  subst ws
  rfl

theorem language_finite (k : ℕ) (qs : List ℕ) (U : List Node) :
    (language k qs U).Finite := by
  let : Finite Node := finite_nodes
  induction qs generalizing U with
  | nil => exact (Set.finite_singleton _).subset (nil_subset k U)
  | cons q qs ih =>
    have fin : (⋃ v : Node, List.cons (tableWord v q) '' language k qs [v]).Finite :=
      Set.finite_iUnion fun v => (ih [v]).image _
    apply fin.subset
    rintro _ ⟨u, _, ws, path, len, rfl⟩
    cases ws with
    | nil => simp at len
    | cons v vs =>
      rw [route] at path
      have l : vs.length = qs.length := Nat.succ.inj len
      exact Set.mem_iUnion.mpr ⟨v, spell qs vs, ⟨v, by simp, vs, path.2, l, rfl⟩, rfl⟩

theorem cost_nil (k : ℕ) {U : List Node} (h : U ≠ []) : cost k [] U = 1 := by
  have eq : language k [] U = {[]} := by
    refine Set.Subset.antisymm (nil_subset k U) ?_
    rintro ys rfl
    cases U with
    | nil => contradiction
    | cons u us => exact ⟨u, by simp, [], True.intro, rfl, rfl⟩
  simp [cost, eq]

private def grouped (k : ℕ) (qs : List ℕ) (gs : List (List Bool × List Node)) :
    Set (List (List Bool)) :=
  {ys | ∃ c ∈ gs, ∃ zs ∈ language k qs c.2, c.1 :: zs = ys}

private theorem grouped_cons (k : ℕ) (qs : List ℕ) (c : List Bool × List Node)
    (gs : List (List Bool × List Node)) :
    grouped k qs (c :: gs) = List.cons c.1 '' language k qs c.2 ∪ grouped k qs gs := by
  ext ys
  constructor
  · rintro ⟨d, hd, zs, hz, e⟩
    rcases List.mem_cons.mp hd with rfl | tail
    · exact Or.inl ⟨zs, hz, e⟩
    · exact Or.inr ⟨d, tail, zs, hz, e⟩
  · rintro (⟨zs, hz, e⟩ | ⟨d, hd, zs, hz, e⟩)
    · exact ⟨c, by simp, zs, hz, e⟩
    · exact ⟨d, List.mem_cons.mpr (.inr hd), zs, hz, e⟩

private theorem count_groups (k : ℕ) (qs : List ℕ) (gs : List (List Bool × List Node))
    (distinct : (gs.map Prod.fst).Nodup) :
    (grouped k qs gs).Finite ∧
    ((grouped k qs gs).ncard : ℤ) = (gs.map fun c => cost k qs c.2).sum := by
  induction gs with
  | nil =>
    have empty : grouped k qs [] = ∅ := by ext; simp [grouped]
    simp [empty]
  | cons c gs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨rest, count⟩ := ih distinct.2
    have head := (language_finite k qs c.2).image (List.cons c.1)
    have disjoint : Disjoint (List.cons c.1 '' language k qs c.2) (grouped k qs gs) := by
      rw [Set.disjoint_left]
      rintro _ ⟨ys, _, rfl⟩ ⟨d, hd, zs, _, eq⟩
      exact distinct.1 (List.mem_map.mpr ⟨d, hd, (List.cons.inj eq).1⟩)
    have inj : Function.Injective (List.cons c.1) := fun _ _ e => (List.cons.inj e).2
    rw [grouped_cons]
    refine ⟨head.union rest, ?_⟩
    rw [Set.ncard_union_eq disjoint head rest, Set.ncard_image_of_injective _ inj,
      Nat.cast_add, count, List.map_cons, List.sum_cons]
    rfl

theorem cost_step {k q : ℕ} {U : List Node} (qs : List ℕ)
    (groups : List (List Bool × List Node))
    (distinct : (groups.map Prod.fst).Nodup)
    (correct : ∀ v : Node, (∃ u ∈ U, edge k u v) ↔ ∃ c ∈ groups, v ∈ c.2)
    (mono : ∀ c ∈ groups, ∀ v ∈ c.2, tableWord v q = c.1) :
    cost k (q :: qs) U = (groups.map fun c => cost k qs c.2).sum := by
  have eq : language k (q :: qs) U = grouped k qs groups := by
    ext ys
    constructor
    · rintro ⟨u, hu, ws, path, len, rfl⟩
      cases ws with
      | nil => simp at len
      | cons v vs =>
        rw [route] at path
        have l : vs.length = qs.length := Nat.succ.inj len
        obtain ⟨c, hc, hv⟩ := (correct v).mp ⟨u, hu, path.1⟩
        refine ⟨c, hc, spell qs vs, ⟨v, hv, vs, path.2, l, rfl⟩, ?_⟩
        change c.1 :: spell qs vs = tableWord v q :: spell qs vs
        rw [mono c hc v hv]
    · rintro ⟨c, hc, _, ⟨v, hv, vs, path, len, rfl⟩, rfl⟩
      obtain ⟨u, hu, step⟩ := (correct v).mpr ⟨c, hc, hv⟩
      refine ⟨u, hu, v :: vs, ?_, by simp [len], ?_⟩
      · rw [route]
        exact ⟨step, path⟩
      · change tableWord v q :: spell qs vs = c.1 :: spell qs vs
        rw [mono c hc v hv]
  rw [cost, eq, Nat.card_coe_set_eq]
  exact (count_groups k qs groups distinct).2

theorem range_positive {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    Set.range (fun q : {q : Query // 0 < q.len} => positiveWord k s q.val) =
      language k (widths k s) [initial] := by
  ext ys
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    exact ⟨initial, by simp, _, trace_route hk s (q.pos false) (q.pos true) hq,
      (trace_length _ _ _ _ _).trans (widths_length k s).symm, rfl⟩
  · rintro ⟨v, hv, ws, path, len, rfl⟩
    simp only [List.mem_singleton] at hv
    subst v
    obtain ⟨a, b, n, pos, e⟩ := (realizable hk ws).mp path
    rw [len, widths_length] at e
    let q : Query := ⟨fun i => if i then b else a, n⟩
    refine ⟨⟨q, pos⟩, ?_⟩
    change spell (widths k s) (trace k s a b n) = spell (widths k s) ws
    rw [e]

end MarkerExact
