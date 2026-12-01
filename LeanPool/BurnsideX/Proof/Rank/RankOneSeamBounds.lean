/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.Ring.Parity
public import LeanPool.BurnsideX.Proof.Rank.RankOneSeams

/-!
# Bounded signed runs under explicit rank-one seam replacement

These are closed word lemmas for supplied seams. No selected-triangle family
or paper canonical-word classification is assumed or defined.
-/

@[expose] public section

namespace BurnsideX.Proof.RankOneSeamBounds

open ART -- Pinned upstream proof declarations

/-- Bounded constant signed runs stay bounded when two lists meet at distinct
generator indices. A constant run cannot straddle that join. -/
theorem signed_run_bound_append {ι : Type*} (P Q : List (ι × Bool)) (h : ℕ)
    (hP : ∀ i b k, List.replicate k (i, b) <:+: P → k ≤ h)
    (hQ : ∀ i b k, List.replicate k (i, b) <:+: Q → k ≤ h)
    (hjoin : ∀ x ∈ P.getLast?, ∀ y ∈ Q.head?, x.1 ≠ y.1) :
    ∀ i b k, List.replicate k (i, b) <:+: P ++ Q → k ≤ h := by
  intro i b k hsub
  rcases List.infix_append_iff_ne_nil.mp hsub with hleft | hright | hcross
  · exact hP i b k hleft
  · exact hQ i b k hright
  · obtain ⟨L, R, hL, hR, heq, hLsuff, hRpref⟩ := hcross
    obtain ⟨_, hLrep, hRrep⟩ := List.replicate_eq_append_iff.mp heq
    have hLlast : L.getLast hL = (i, b) :=
      (List.eq_replicate_iff.mp hLrep).2 _ (List.getLast_mem hL)
    have hRhead : R.head hR = (i, b) :=
      (List.eq_replicate_iff.mp hRrep).2 _ (List.head_mem hR)
    have hlast : P.getLast? = some (i, b) := by
      rw [List.getLast?_eq_some_getLast (hLsuff.ne_nil hL), ← hLsuff.getLast hL, hLlast]
    have hhead : Q.head? = some (i, b) := by
      rw [List.head?_eq_some_head (hRpref.ne_nil hR), ← hRpref.head hR, hRhead]
    exact False.elim (hjoin (i, b) hlast (i, b) hhead rfl)

/-- A nonempty short run between bounded lists preserves the global signed-run
bound when both neighboring generators differ from the inserted generator. -/
theorem signed_run_bound_append_replicate {ι : Type*}
    (P Q : List (ι × Bool)) (a : ι × Bool) (h t : ℕ) (ht : 0 < t) (hth : t ≤ h)
    (hP : ∀ i b k, List.replicate k (i, b) <:+: P → k ≤ h)
    (hQ : ∀ i b k, List.replicate k (i, b) <:+: Q → k ≤ h)
    (hleft : ∀ x ∈ P.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ Q.head?, a.1 ≠ x.1) :
    ∀ i b k, List.replicate k (i, b) <:+: P ++ List.replicate t a ++ Q → k ≤ h := by
  have hblock : ∀ i b k, List.replicate k (i, b) <:+: List.replicate t a → k ≤ h := by
    intro i b k hk
    have hlen := hk.length_le
    simp only [List.length_replicate] at hlen
    exact hlen.trans hth
  have hfirst : ∀ i b k, List.replicate k (i, b) <:+: P ++ List.replicate t a → k ≤ h := by
    apply signed_run_bound_append _ _ h hP hblock
    intro x hx y hy
    have hya := List.eq_of_mem_replicate (List.mem_of_mem_head? hy)
    rw [hya]
    exact hleft x hx
  apply signed_run_bound_append _ _ h hfirst hQ
  intro x hx y hy
  have hnonempty : List.replicate t a ≠ [] := by
    rw [ne_eq, List.replicate_eq_nil_iff]
    omega
  rw [List.getLast?_append_of_ne_nil _ hnonempty] at hx
  have hxa := List.eq_of_mem_replicate (List.mem_of_mem_getLast? hx)
  rw [hxa]
  exact hright y hy

/-- The opposite-sign complement of an overflowing balanced seam has positive
length at most half the odd modulus, and closes the exponent sum to n. -/
theorem overflow_complement_bounds (n : ℕ) (hn : Odd n) (u v : ℕ)
    (hu : u ≤ n / 2) (hv : v ≤ n / 2) (hover : n / 2 < u + v) :
    0 < n - u - v ∧ n - u - v ≤ n / 2 ∧ u + v + (n - u - v) = n := by
  have hhalf := Nat.two_mul_div_two_add_one_of_odd hn
  omega

/-- If the joined same-letter run is already short, no seam correction is
needed to preserve the bounded-run condition. -/
theorem signed_run_bound_unchanged_seam {ι : Type*}
    (P Q : List (ι × Bool)) (a : ι × Bool) (n u v : ℕ)
    (hpos : 0 < u + v) (hsum : u + v ≤ n / 2)
    (hP : ∀ i b k, List.replicate k (i, b) <:+: P → k ≤ n / 2)
    (hQ : ∀ i b k, List.replicate k (i, b) <:+: Q → k ≤ n / 2)
    (hleft : ∀ x ∈ P.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ Q.head?, a.1 ≠ x.1) :
    ∀ i b k, List.replicate k (i, b) <:+:
      P ++ List.replicate u a ++ List.replicate v a ++ Q → k ≤ n / 2 := by
  have hword : P ++ List.replicate u a ++ List.replicate v a ++ Q =
      P ++ List.replicate (u + v) a ++ Q := by
    rw [List.append_assoc P, List.replicate_append_replicate]
  rw [hword]
  exact signed_run_bound_append_replicate P Q a (n / 2) (u + v) hpos hsum hP hQ hleft hright

/-- The nonempty opposite-sign complement of an overflowing balanced seam is
globally bounded, including at both outer joins. -/
theorem signed_run_bound_overflow_seam {ι : Type*}
    (P Q : List (ι × Bool)) (a : ι × Bool) (n : ℕ) (hn : Odd n) (u v : ℕ)
    (hu : u ≤ n / 2) (hv : v ≤ n / 2) (hover : n / 2 < u + v)
    (hP : ∀ i b k, List.replicate k (i, b) <:+: P → k ≤ n / 2)
    (hQ : ∀ i b k, List.replicate k (i, b) <:+: Q → k ≤ n / 2)
    (hleft : ∀ x ∈ P.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ Q.head?, a.1 ≠ x.1) :
    ∀ i b k, List.replicate k (i, b) <:+:
      P ++ List.replicate (n - u - v) (a.1, !a.2) ++ Q → k ≤ n / 2 := by
  obtain ⟨ht, hth, _⟩ := overflow_complement_bounds n hn u v hu hv hover
  exact signed_run_bound_append_replicate P Q (a.1, !a.2) (n / 2) (n - u - v)
    ht hth hP hQ hleft hright

/-- A constant raw word is the corresponding power of its singleton word. -/
theorem mk_replicate_eq_pow_singleton {ι : Type*} (a : ι × Bool) (k : ℕ) :
    FreeGroup.mk (List.replicate k a) = (FreeGroup.mk [a]) ^ k := by
  rw [FreeGroup.pow_mk, List.flatten_replicate_singleton]

/-- Complementing the supplied seam preserves its rank-one coset in arbitrary
raw-word contexts. This is equality in the quotient, not literal word equality. -/
theorem rankOne_quotient_raw_complementary_seam {m : ℕ}
    (n : ℕ) (P Q : List (Fin m × Bool)) (a : Fin m × Bool) (u v t : ℕ)
    (hsum : u + v + t = n) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
      (FreeGroup.mk (P ++ List.replicate u a ++ List.replicate v a ++ Q)) =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
      (FreeGroup.mk (P ++ List.replicate t (a.1, !a.2) ++ Q)) := by
  let A : FreeGroup (Fin m) := FreeGroup.mk [a]
  have hA : A.toWord.length = 1 := by
    change (FreeGroup.mk [a]).toWord.length = 1
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
    rfl
  have hinv : FreeGroup.mk [(a.1, !a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk]
    rfl
  have hbase := BurnsideX.Proof.rankOne_quotient_complementary_seam n A hA u v t hsum
  have hcontext := congrArg
    (fun z => QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
      (FreeGroup.mk P) * z *
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
            (FreeGroup.mk Q)) hbase
  simpa only [← FreeGroup.mul_mk, mk_replicate_eq_pow_singleton, hinv, A, map_mul,
    mul_assoc] using hcontext

/-- A complete explicit overflowing seam replacement: its literal output is
reduced and balanced and represents the same rank-one quotient element. -/
theorem overflow_seam_closed {m : ℕ}
    (n : ℕ) (hn : Odd n) (P Q : List (Fin m × Bool)) (a : Fin m × Bool) (u v : ℕ)
    (hu : u ≤ n / 2) (hv : v ≤ n / 2) (hover : n / 2 < u + v)
    (hPred : FreeGroup.IsReduced P) (hQred : FreeGroup.IsReduced Q)
    (hP : ∀ i b k, List.replicate k (i, b) <:+: P → k ≤ n / 2)
    (hQ : ∀ i b k, List.replicate k (i, b) <:+: Q → k ≤ n / 2)
    (hleft : ∀ x ∈ P.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ Q.head?, a.1 ≠ x.1) :
    FreeGroup.IsReduced (P ++ List.replicate (n - u - v) (a.1, !a.2) ++ Q) ∧
      (∀ i b k, List.replicate k (i, b) <:+:
        P ++ List.replicate (n - u - v) (a.1, !a.2) ++ Q → k ≤ n / 2) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
        (FreeGroup.mk (P ++ List.replicate u a ++ List.replicate v a ++ Q)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, BurnsideX.Proof.relators n i))
        (FreeGroup.mk (P ++ List.replicate (n - u - v) (a.1, !a.2) ++ Q)) := by
  obtain ⟨ht, _, hsum⟩ := overflow_complement_bounds n hn u v hu hv hover
  exact ⟨BurnsideX.Proof.isReduced_opposite_sign_seam P Q a (n - u - v) ht hPred hQred hleft hright,
    signed_run_bound_overflow_seam P Q a n hn u v hu hv hover hP hQ hleft hright,
    rankOne_quotient_raw_complementary_seam n P Q a u v (n - u - v) hsum⟩

end BurnsideX.Proof.RankOneSeamBounds
