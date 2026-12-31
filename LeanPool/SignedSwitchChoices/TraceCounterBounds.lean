/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterCore

/-! Universal bounds for arbitrary alternating-trail partitions. -/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H : Graph n} {P : List (Walk n)} {p q : Nat}

theorem chain_length (a z : Fin n) (vs : List (Fin n)) :
    (chain a z vs).length = vs.length + 1 := by
  induction vs generalizing a with
  | nil => rfl
  | cons b vs ih => simp only [chain, List.length_cons, ih]

/-- No length assumption is part of Trail. Odd lengths one and three
fail the pair test. A closed walk of length two repeats its sole
undirected edge even if it traverses it in opposite directions. -/
theorem four_le {W : Walk n} (h : Trail G H W) : 4 ≤ W.edges.length := by
  rcases W with ⟨a, vs⟩
  cases vs with
  | nil => simp [Trail, Walk.edges, chain, pairs] at h
  | cons b xs =>
    cases xs with
    | nil => simp [Trail, Walk.edges, chain, edge_comm b a] at h
    | cons c ys =>
      cases ys with
      | nil => simp [Trail, Walk.edges, chain, pairs] at h
      | cons d rest =>
        change 4 ≤ (chain a a (b :: c :: d :: rest)).length
        rw [chain_length]
        simp only [List.length_cons]
        omega

private theorem flatBound (P : List (Walk n)) (each : ∀ W ∈ P, Trail G H W) :
    4*P.length ≤ (P.flatMap Walk.edges).length := by
  induction P with
  | nil => simp
  | cons W P ih =>
    have h := four_le (each W (List.mem_cons_self ..))
    have k := ih (fun T ht => each T (List.mem_cons_of_mem _ ht))
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem countBound (hp : Partition G H P) :
    4*P.length ≤ (diff G H).length := by
  rw [← hp.2.2.length_eq]
  exact flatBound P hp.1

theorem nonemptyCount (hp : Partition G H P) (hne : 0 < (diff G H).length) :
    1 ≤ P.length := by
  rw [← hp.2.2.length_eq] at hne
  cases P with
  | nil => simp at hne
  | cons _ _ => simp

theorem extremes (one : Attained G H 1) (top : Attained G H p)
    (nonempty : 0 < (diff G H).length) (small : (diff G H).length < 4*(p+1)) :
    Minimum G H 1 ∧ Maximum G H p := by
  refine ⟨⟨one, fun _ hp => nonemptyCount hp nonempty⟩, top, ?_⟩
  intro T ht
  have h := countBound ht
  omega

theorem maximum_unique (a : Maximum G H p) (b : Maximum G H q) : p = q := by
  obtain ⟨P,hp,ep⟩ := a.1
  obtain ⟨Q,hq,eq⟩ := b.1
  have h := a.2 Q hq
  have k := b.2 P hp
  omega

theorem minimum_unique (a : Minimum G H p) (b : Minimum G H q) : p = q := by
  obtain ⟨P,hp,ep⟩ := a.1
  obtain ⟨Q,hq,eq⟩ := b.1
  have h := a.2 Q hq
  have k := b.2 P hp
  omega

theorem maxStep_of (a : Maximum G H p) (b : Maximum G' H q)
    (s : Step G G' H p q) : MaxStep G G' H := by
  intro i j hi hj
  rw [maximum_unique hi a, maximum_unique hj b]
  exact s

/-- On four to seven discrepancy edges a partition has a single member,
which contains every two specified discrepancy edges. -/
theorem forcedTogether (hp : Partition G H P)
    (pos : 0 < (diff G H).length) (lt : (diff G H).length < 8)
    {e f : Edge n} (he : e ∈ diff G H) (hf : f ∈ diff G H) :
    P.length = 1 ∧ Together P e f := by
  have a := countBound hp
  have b := nonemptyCount hp pos
  have one : P.length = 1 := by omega
  refine ⟨one, ?_⟩
  obtain ⟨W, rfl⟩ := List.length_eq_one_iff.mp one
  have ae := hp.2.2.mem_iff.mpr he
  have af := hp.2.2.mem_iff.mpr hf
  refine ⟨W, List.mem_cons_self .., ?_, ?_⟩
  · simpa using ae
  · simpa using af

end TraceCounter
