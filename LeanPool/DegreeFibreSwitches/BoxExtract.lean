/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxBasics

/-!
# Extracting one alternating closed walk from balanced edge copies

The two-step degree invariant uses the idea of finishChain from
TraceCounterExtract.lean in Signed Switch Choices (commit 44628da).
Here the colours are independent lists.
Each step moves one copy to the front and records a permutation, even when
that pair occurs again on either list. No simplicity or disjointness
hypothesis is needed beyond the absence of loops.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Expose one incident copy, orienting its traversal from the specified end. -/
private theorem expose_incident {G : Graph n} {a : Fin n}
    (hc : Clean G) (hd : 0 < deg G a) :
    ∃ (b : Fin n) (H : Graph n), a ≠ b ∧ G.Perm (edge a b :: H) ∧ Clean H := by
  unfold deg at hd
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hd
  obtain ⟨hm, hs⟩ := List.mem_filter.mp he
  obtain ⟨x, y, hxy⟩ := List.mem_iff_append.mp hm
  have perm : G.Perm (e :: (x ++ y)) := by
    rw [hxy]
    exact List.perm_middle
  have clean : Clean (x ++ y) := by
    intro f hf
    exact hc f (perm.mem_iff.mpr (List.mem_cons_of_mem e hf))
  have lt := hc e hm
  have ne : e.1 ≠ e.2 := fun h => Nat.ne_of_lt lt (congrArg Fin.val h)
  rcases of_decide_eq_true hs with ha | ha
  · subst a
    refine ⟨e.2, x ++ y, ne, ?_, clean⟩
    rw [edge_of_lt lt]
    exact perm
  · subst a
    refine ⟨e.1, x ++ y, Ne.symm ne, ?_, clean⟩
    rw [edge_comm, edge_of_lt lt]
    exact perm

/-- Two steps preserve the endpoint imbalance. The recursion consumes a red
copy each time and stops at the first return after a blue step. -/
private theorem return_to_start (fuel : Nat) {z a : Fin n} {R B : Graph n}
    (hr : Clean R) (hb : Clean B) (len : R.length ≤ fuel) (pos : 0 < deg R a)
    (bal : ∀ t, deg R t + (if z = t then 1 else 0) =
      deg B t + (if a = t then 1 else 0)) :
    ∃ (w : List (Fin n)) (R' B' : Graph n), w.length % 2 = 1 ∧
      R.Perm (evens (walk a w z) ++ R') ∧ B.Perm (odds (walk a w z) ++ B') := by
  induction fuel generalizing a R B with
  | zero =>
    have emp : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [emp] at pos
  | succ fuel ih =>
    obtain ⟨b, R₁, hab, pr, hr₁⟩ := expose_incident hr pos
    have blue : 0 < deg B b := by
      have h := bal b
      rw [deg_perm pr, deg_cons_edge _ _ _ _ hab] at h
      rw [ite_eq_right hab, ite_eq_left (rfl : b = b)] at h
      omega
    obtain ⟨c, B₁, hbc, pb, hb₁⟩ := expose_incident hb blue
    by_cases close : c = z
    · subst c
      exact ⟨[b], R₁, B₁, rfl, pr, pb⟩
    have balance : ∀ t, deg R₁ t + (if z = t then 1 else 0) =
        deg B₁ t + (if c = t then 1 else 0) := by
      intro t
      have h := bal t
      rw [deg_perm pr, deg_perm pb, deg_cons_edge _ _ _ _ hab,
          deg_cons_edge _ _ _ _ hbc] at h
      omega
    have red : 0 < deg R₁ c := by
      have h := balance c
      rw [ite_eq_right (Ne.symm close), ite_eq_left (rfl : c = c)] at h
      omega
    have shorter : R₁.length ≤ fuel := by
      have h := pr.length_eq
      rw [List.length_cons] at h
      omega
    obtain ⟨w, R', B', odd, r, s⟩ := ih hr₁ hb₁ shorter red balance
    refine ⟨b :: c :: w, R', B', ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [walk] using
        pr.trans (List.Perm.cons _ r)
    · simpa [walk] using
        pb.trans (List.Perm.cons _ s)

/-- A balanced pair with a red copy contains a nonempty alternating closed
walk. The two permutations account separately for every unused copy. -/
theorem extract_walk {R B : Graph n} (hr : Clean R) (hb : Clean B)
    (hs : Same R B) (hn : R ≠ []) :
    ∃ (a : Fin n) (w : List (Fin n)) (R' B' : Graph n), w.length % 2 = 1 ∧
      R.Perm (evens (walk a w a) ++ R') ∧ B.Perm (odds (walk a w a) ++ B') := by
  cases R with
  | nil => exact False.elim (hn rfl)
  | cons e R =>
    have pos : 0 < deg (e :: R) e.1 := by simp [deg]
    refine ⟨e.1, return_to_start (R.length + 1) hr hb (Nat.le_refl _) pos ?_⟩
    intro t
    rw [hs t]

end DegreeBox
