/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityQuota
public import LeanPool.MixedParityCertificates.ParityReserve

/-!
# Pairwise reserves on a complete split support

The first d labels form a clique and every one of them is adjacent to
each later vertex. The hypothesis Expansion with w = 1 allows arbitrary
positive multiplicities on these pairs, as well as loops.

For two queried vertices consider labels 0 through d, inclusive.
An endpoint in the clique rules out its own label. An endpoint outside
the clique rules out label d. The remaining labels give at least d-1
different common neighbors. In particular the outside label d is used
when both queried vertices belong to the clique.
-/

@[expose] public section
namespace ParitySplit

open ParityRaw ParityQuota ParityCommon

variable {V E : Type} {num : V → Nat} {src dst : E → V}
  {r d w q f : Nat} {x y z : V} {e : E} {out es : List E}

/-! ## Reading the support in the original vertex and identity types -/

theorem sorted_pair (A : Expansion num src dst r d w) (ne : x ≠ y)
    (touch : num x < d ∨ num y < d) :
    Pair r d (min (num x) (num y)) (max (num x) (num y)) := by
  have diff : num x ≠ num y := fun eq => ne (A.inj x y eq)
  have hx := A.bound x
  have hy := A.bound y
  unfold Pair
  omega

theorem sorted_hit (A : Expansion num src dst r d w) :
    Hit num src dst e (min (num x) (num y)) (max (num x) (num y)) ↔
      Joins src dst e x y := by
  have same (s t : V) : num s = num t ↔ s = t := ⟨A.inj s t, congrArg num⟩
  unfold Hit Joins
  rw [← same (src e) x, ← same (dst e) y, ← same (src e) y, ← same (dst e) x]
  omega

theorem input_adj (A : Expansion num src dst r d w) (ne : x ≠ y)
    (touch : num x < d ∨ num y < d) :
    Adj src dst (fun _ => True) [] [] x y := by
  obtain ⟨ds, _, size, group⟩ := A.many _ _ (sorted_pair A ne touch)
  cases ds with
  | nil =>
    have pos := A.positive
    rw [List.length_nil] at size
    omega
  | cons e tail =>
    exact ⟨by simp, by simp, ne, e, trivial, by simp,
      (sorted_hit (x := x) (y := y) (e := e) A).mp (group e (by simp))⟩

/-! ## A common neighborhood with at least d-1 distinct vertices -/

private theorem range_unique (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, ParityModel.Network.nodup_last]
    exact ⟨ih, fun hit => Nat.lt_irrefl n (List.mem_range.mp hit)⟩

/-- The two excluded labels may coincide. Neither the list of excluded
labels nor the two queried vertices have to be distinct for this bound. -/
theorem candidates (A : Expansion num src dst r d w) (outside : d < r)
    (x y : V) :
    ∃ ns : List V, ns.Nodup ∧ d-1 ≤ ns.length ∧
      ∀ z, z ∈ ns ↔ num z ≤ d ∧
        num z ≠ min (num x) d ∧ num z ≠ min (num y) d := by
  let P (z : V) := num z ≤ d ∧
    num z ≠ min (num x) d ∧ num z ≠ min (num y) d
  have slots : ParityForcing.AtMost P (d+1) :=
    ⟨num, fun _ hz => Nat.succ_le_succ hz.1, fun u v _ _ eq => A.inj u v eq⟩
  obtain ⟨ns, nd, mem, _⟩ := ParityModel.slots_list slots
  refine ⟨ns, nd, ?_, mem⟩
  have sub : List.range (d+1) ⊆ min (num x) d :: min (num y) d :: ns.map num := by
    intro i hi
    have bound := List.mem_range.mp hi
    rw [List.mem_cons, List.mem_cons]
    by_cases left : i = min (num x) d
    · exact Or.inl left
    by_cases right : i = min (num y) d
    · exact Or.inr (Or.inl right)
    obtain ⟨v, hv⟩ := A.onto i (by omega)
    refine Or.inr (Or.inr (List.mem_map.mpr ⟨v, (mem v).mpr ?_, hv⟩))
    unfold P
    rw [hv]
    exact ⟨by omega, left, right⟩
  have lower := (range_unique (d+1)).length_le_of_subset sub
  rw [List.length_range, List.length_cons, List.length_cons, List.length_map] at lower
  omega

private theorem candidate_adj (A : Expansion num src dst r d w)
    (bound : num z ≤ d) (skip : num z ≠ min (num x) d) :
    Adj src dst (fun _ => True) [] [] x z := by
  have diff : num x ≠ num z := by omega
  exact input_adj A (fun eq => diff (congrArg num eq)) (by omega)

theorem redundant (A : Expansion num src dst r d w) (outside : d < r) :
    ParityReserve.Redundant src dst (fun _ => True) (d-1) := by
  intro x y _
  obtain ⟨ns, nd, size, mem⟩ := candidates A outside x y
  refine ⟨ns, nd, size, ?_⟩
  intro z hz
  obtain ⟨bound, left, right⟩ := (mem z).mp hz
  exact ⟨candidate_adj A bound left, candidate_adj A bound right⟩

/-! ## The truncated multiplicity bound -/

/-- Retain every identity of a pair or at least f+3-d distinct ones. -/
theorem good_of_reserve (A : Expansion num src dst r d w) (outside : d < r)
    (legal : d ≤ f+2) (reserve : ParityReserve.Reserve src dst out (f+3-d)) :
    Good src dst f out := by
  have two := A.two
  exact ParityReserve.good_of_sum (f := f) (redundant A outside) reserve
    (by omega) (by omega)

/-- In particular take w = 1. Each unordered pair can have its own
multiplicity m. Keeping at least min(m, f+3-d) distinct identities
suffices. The candidate list may repeat identities or include loops. -/
theorem good_of_counts (A : Expansion num src dst r d w) (outside : d < r)
    (legal : d ≤ f+2) (counts : ParityReserve.CountBound src dst out (f+3-d)) :
    Good src dst f out :=
  good_of_reserve A outside legal counts.reserve

/-- For larger cliques, keeping the simple support is enough. -/
theorem good_of_support (A : Expansion num src dst r d w) (outside : d < r)
    (large : f+2 ≤ d)
    (cover : Covers src dst (fun _ => True) (fun e => e ∈ out) [] []) :
    Good src dst f out :=
  ParityReserve.good_of_support (f := f) (redundant A outside) (by omega) cover

/-! ## Reading counts from a full identity list and a candidate list -/

/-- With duplicate-free lists it suffices to compare the filtered
lengths at the sorted support pairs. Outside the support both filtered
lists are empty. No cap or common input multiplicity is needed. -/
theorem counts_of_packets (A : Expansion num src dst r d w)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) (nd : out.Nodup)
    (quota : ∀ a b, Pair r d a b →
      min (kept num src dst es a b).length q ≤ (kept num src dst out a b).length) :
    ParityReserve.CountBound src dst out q := by
  intro x y ne
  by_cases touch : num x < d ∨ num y < d
  · let a := min (num x) (num y)
    let b := max (num x) (num y)
    have pair : Pair r d a b := sorted_pair A ne touch
    have ends (e : E) : Hit num src dst e a b ↔ Joins src dst e x y :=
      sorted_hit (x := x) (y := y) (e := e) A
    refine ⟨kept num src dst es a b, kept num src dst out a b,
      kept_nodup unique, ?_, kept_nodup nd, ?_, quota a b pair⟩
    · intro e
      rw [mem_kept, ends e]
      exact ⟨fun h => h.2, fun hit => ⟨full e, hit⟩⟩
    · intro e
      rw [mem_kept, ends e]
  · have none (e : E) (hit : Joins src dst e x y) : False := by
      have diff : num x ≠ num y := fun eq => ne (A.inj x y eq)
      apply touch
      rcases hit with ⟨l, r⟩ | ⟨l, r⟩
      · have h := A.support e (by rw [l, r]; exact diff)
        rw [l, r] at h
        exact h
      · have h := A.support e (by rw [l, r]; exact Ne.symm diff)
        rw [l, r] at h
        exact Or.elim h Or.inr Or.inl
    refine ⟨[], [], List.nodup_nil, ?_, List.nodup_nil, ?_, by change min 0 q ≤ 0; omega⟩
    · intro e
      exact ⟨fun h => by simp at h, fun h => False.elim (none e h)⟩
    · intro e
      exact ⟨fun h => by simp at h, fun h => False.elim (none e h.2)⟩

/-- A complete split support with arbitrary positive multiplicities,
using the original list representation and only the sorted support pairs. -/
theorem good_of_packets (A : Expansion num src dst r d 1) (outside : d < r)
    (legal : d ≤ f+2) (unique : es.Nodup) (full : ∀ e, e ∈ es) (nd : out.Nodup)
    (quota : ∀ a b, Pair r d a b →
      min (kept num src dst es a b).length (f+3-d) ≤
        (kept num src dst out a b).length) :
    Good src dst f out :=
  good_of_counts A outside legal (counts_of_packets A unique full nd quota)

end ParitySplit
end
