/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParitySplit

/-!
# Exact quotas for unequal multiplicities on a complete split support

Test one pair at a time. If failing its retained identities and deleting
d - 2 clique vertices is affordable, the pair cannot have any omitted
identity. The multiplicities of all other support pairs need only be
positive. Sufficiency uses the common neighborhoods of the split graph.
-/

@[expose] public section
namespace ParityExactSplit

open ParityForcing ParityModel ParityQuota ParityRaw

variable {V E : Type} {num : V → Nat} {src dst : E → V}
  {r d w f a b : Nat} {es out ds : List E}

/-- A local test on the retained identities of one support pair. The
test list may use any order. Its length alone is charged to the budget. -/
theorem force_all (A : Expansion num src dst r d w)
    (good : Good src dst f out) (pair : Pair r d a b)
    (packet : ∀ e, e ∈ ds ↔ e ∈ out ∧ Hit num src dst e a b)
    (budget : d-2 + ds.length ≤ f) :
    ∀ e, Hit num src dst e a b → e ∈ out := by
  obtain ⟨M, left, right, labels⟩ := A.represent
  have cert : Certificate r f M.input (fun c => c ∈ out.map M.code) := by
    apply (M.list_iff out).mp
    apply (ParityRaw.good_iff M).mp
    rw [left, right]
    exact good
  have ends (e : E) (x z : Nat) : Ends (M.code e) x z ↔ Hit num src dst e x z := by
    unfold Ends Hit
    rw [M.lo, M.hi, labels, left, right]
  have support (c : Copy) (h : M.input c) (ne : c.lo ≠ c.hi) :
      c.lo < d ∨ c.hi < d := by
    obtain ⟨e, _, rfl⟩ := h
    rw [M.lo, M.hi, labels, left, right] at ne ⊢
    exact A.support e ne
  have complete (x z : Nat) (p : Pair r d x z) :
      ∃ c, M.input c ∧ Ends c x z := by
    obtain ⟨xs, _, size, hit⟩ := A.many x z p
    cases xs with
    | nil =>
      have pos := A.positive
      rw [List.length_nil] at size
      omega
    | cons e tail =>
      exact ⟨M.code e, ⟨e, trivial, rfl⟩, (ends e x z).mpr (hit e (by simp))⟩
  let F : Graph := fun c => c ∈ ds.map M.code
  have small : AtMost F (ds.length + 1 - 1) :=
    slots_of_list (xs := ds.map M.code) (fun _ => Iff.rfl) (by simp)
  have failed (c : Copy) (h : F c) : M.input c ∧ Ends c a b := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨e, trivial, rfl⟩, (ends e a b).mpr ((packet e).mp he).2⟩
  have removed (c : Copy) (h : c ∈ out.map M.code) (inc : Ends c a b) : F c := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨e, (packet e).mpr ⟨he, (ends e a b).mp inc⟩, rfl⟩
  have all := force_pair (w := ds.length + 1) cert A.two A.order (by omega)
    support complete pair small failed removed
  intro e hit
  have h := all (M.code e) ⟨e, trivial, rfl⟩ ((ends e a b).mpr hit)
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp h
  exact M.einj u e eq ▸ ((packet u).mp hu).1

/-- If the output is below the untruncated quota, all identities of
that pair are present. This implication needs no output uniqueness. -/
theorem all_of_short (A : Expansion num src dst r d w)
    (good : Good src dst f out) (pair : Pair r d a b)
    (short : (kept num src dst out a b).length < f+3-d) :
    ∀ e, Hit num src dst e a b → e ∈ out := by
  have two := A.two
  exact force_all (ds := kept num src dst out a b) A good pair
    (fun _ => mem_kept) (by omega)

/-- Even equality of the input multiplicity and the quota forces every
individual identity. An arbitrary full input listing suffices here. -/
theorem all_of_small_input (A : Expansion num src dst r d w)
    (good : Good src dst f out) (pair : Pair r d a b)
    (full : ∀ e, e ∈ es)
    (small : (kept num src dst es a b).length ≤ f+3-d) :
    ∀ e, Hit num src dst e a b → e ∈ out := by
  obtain ⟨xs, nd, mem, _⟩ := slots_list (list_slots (kept num src dst out a b))
  have packet (e : E) : e ∈ xs ↔ e ∈ out ∧ Hit num src dst e a b :=
    (mem e).trans mem_kept
  intro e hit
  apply Classical.byContradiction
  intro absent
  have fresh : (e :: xs).Nodup :=
    List.nodup_cons.mpr ⟨fun h => absent ((packet e).mp h).1, nd⟩
  have inside : e :: xs ⊆ kept num src dst es a b := by
    intro c hc
    refine mem_kept.mpr ⟨full c, ?_⟩
    rcases List.mem_cons.mp hc with eq | tail
    · exact eq.symm ▸ hit
    · exact ((packet c).mp tail).2
  have le := fresh.length_le_of_subset inside
  rw [List.length_cons] at le
  have two := A.two
  exact absent (force_all A good pair packet (by omega) e hit)

/-- Necessity only uses a duplicate-free sublist of the input. It is
independent of the existence of a vertex outside the clique. -/
theorem packets_of_good (A : Expansion num src dst r d w)
    (unique : es.Nodup) (good : Good src dst f out) :
    ∀ a b, Pair r d a b →
      min (kept num src dst es a b).length (f+3-d) ≤
        (kept num src dst out a b).length := by
  intro a b pair
  by_cases short : (kept num src dst out a b).length < f+3-d
  · have all := all_of_short A good pair short
    have sub : kept num src dst es a b ⊆ kept num src dst out a b := by
      intro e he
      have hit := (mem_kept.mp he).2
      exact mem_kept.mpr ⟨all e hit, hit⟩
    have nd : (kept num src dst es a b).Nodup := kept_nodup unique
    have le := nd.length_le_of_subset sub
    omega
  · omega

/-- Exact classification in terms of the input list and the candidate
list. The hypothesis with weight one requires just the split support.
The number of identities may vary freely from pair to pair. -/
theorem good_iff_packets (A : Expansion num src dst r d 1)
    (outside : d < r) (legal : d ≤ f+2)
    (unique : es.Nodup) (full : ∀ e, e ∈ es) (nd : out.Nodup) :
    Good src dst f out ↔
    ∀ a b, Pair r d a b →
      min (kept num src dst es a b).length (f+3-d) ≤
        (kept num src dst out a b).length :=
  ⟨packets_of_good A unique, ParitySplit.good_of_packets A outside legal unique full nd⟩

/-- Counting distinct identities on the original vertex pairs also
works when the candidate list contains repetitions. -/
theorem good_iff_counts (A : Expansion num src dst r d w)
    (outside : d < r) (legal : d ≤ f+2) :
    Good src dst f out ↔ ParityReserve.CountBound src dst out (f+3-d) := by
  refine ⟨?_, ParitySplit.good_of_counts A outside legal⟩
  intro good
  obtain ⟨es, unique, full⟩ := A.finite
  obtain ⟨ys, ny, mem, _⟩ := slots_list (list_slots out)
  have eq : (fun e => e ∈ ys) = (fun e => e ∈ out) := funext fun e => propext (mem e)
  have clean : Good src dst f ys := by
    unfold Good
    rw [eq]
    exact good
  have counts := ParitySplit.counts_of_packets (q := f+3-d) A unique full ny
    (packets_of_good A unique clean)
  intro x y ne
  obtain ⟨input, retained, ni, mi, nr, mr, size⟩ := counts x y ne
  refine ⟨input, retained, ni, mi, nr, ?_, size⟩
  intro e
  rw [mr e, mem e]

/-- Equivalently, for each nonloop pair retain all its identities
or retain at least f+3-d distinct identities. -/
theorem good_iff_reserve (A : Expansion num src dst r d w)
    (outside : d < r) (legal : d ≤ f+2) :
    Good src dst f out ↔ ParityReserve.Reserve src dst out (f+3-d) :=
  (good_iff_counts A outside legal).trans (ParityReserve.count_iff A.finite)

end ParityExactSplit
end
