/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.ChainBasics
public import LeanPool.RareDistances.ChainCover

/-!
Proofs of the two shared chain lemmas stated in `Chains.lean`:
a subsequence of a chain is a chain, and from any set of points of `B_j` one can extract a
chain containing at least a `1/(6j)` fraction of them (Lemma 4.1(c) and pigeonhole).
-/

@[expose] public section

open Finset

namespace RareDistances.ChainSelect

open scoped Real

open scoped Classical in
theorem isChain_zero (x : ℕ → ℂ) : IsChain 0 x := by
  refine ⟨?_, ?_, ⟨1, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · intro i hi
    exact absurd (Set.mem_Iio.1 hi) (Nat.not_lt_zero _)
  · rintro p ⟨i, hi, -⟩
    exact absurd (Set.mem_Iio.1 hi) (Nat.not_lt_zero _)

open scoped Classical in
/-- A subsequence of a chain is a chain. -/
theorem subseq {m m' : ℕ} {x : ℕ → ℂ} (hx : IsChain m x) {φ : ℕ → ℕ}
    (hφ : ∀ i j, i < j → j < m' → φ i < φ j) (hφm : ∀ i < m', φ i < m) :
    IsChain m' fun i => x (φ i) := by
  obtain ⟨u, hu, hdir⟩ := hx.exists_dir
  refine ⟨?_, ?_, ⟨u, hu, fun i hi => ?_⟩⟩
  · intro i hi j hj hij
    have h : φ i = φ j := hx.injOn (Set.mem_Iio.2 (hφm i hi)) (Set.mem_Iio.2 (hφm j hj)) hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (ne_of_lt (hφ i j hlt hj))
    · exact absurd h.symm (ne_of_lt (hφ j i hlt hi))
  · rintro p ⟨i, hi, rfl⟩ hmem
    apply hx.convex (x (φ i)) ⟨φ i, Set.mem_Iio.2 (hφm i hi), rfl⟩
    refine convexHull_mono ?_ hmem
    rintro q ⟨⟨k, hk, rfl⟩, hqne⟩
    exact ⟨⟨φ k, Set.mem_Iio.2 (hφm k hk), rfl⟩, hqne⟩
  · have hlt := hφ i (i + 1) (Nat.lt_succ_self i) hi
    have h1 := hdir (φ i) (φ (i + 1)) hlt.le (hφm (i + 1) hi)
    have h2 := dist_le_chainLength x hlt.le
    have hc : 0 ≤ Real.cos (π / 6) := by
      rw [Real.cos_pi_div_six]
      positivity
    calc Real.cos (π / 6) * dist (x (φ i)) (x (φ (i + 1)))
        ≤ Real.cos (π / 6) * chainLength x (φ i) (φ (i + 1)) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ ≤ inner ℝ u (x (φ (i + 1)) - x (φ i)) := h1

open scoped Classical in
/-- A finite set of naturals can be listed in increasing order. -/
theorem exists_increasing_enum (s : Finset ℕ) :
    ∃ φ : ℕ → ℕ, (∀ i < #s, φ i ∈ s) ∧ ∀ i k, i < k → k < #s → φ i < φ k := by
  refine ⟨fun i => if h : i < #s then s.orderEmbOfFin rfl ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact s.orderEmbOfFin_mem rfl _
  · intro i k hik hk
    have hi : i < #s := hik.trans hk
    simp only [hi, hk, ↓reduceDIte]
    exact (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hik)

open scoped Classical in
/-- From any set `S` of points of `B_j` one can extract a chain with at least
`(#S - 2 j) / (6 j)` points, all in `S`. -/
theorem exists_chain_subset_outer (A : Finset ℂ) (j : ℕ) (S : Finset ℂ) (hS : S ⊆ outer A j) :
    ∃ (m : ℕ) (x : ℕ → ℂ), IsChain m x ∧ (∀ i < m, x i ∈ S) ∧ #S ≤ 6 * j * m + 2 * j := by
  obtain ⟨t, m, x, E, ht, hE, hch, hmem⟩ := ChainCover.outer_eq_chains A j
  have hcover : S ⊆ E ∪ (univ : Finset (Fin t)).biUnion
      fun a => ((range (m a)).filter fun i => x a i ∈ S).image (x a) := by
    intro p hp
    rcases (hmem p).1 (hS hp) with h | ⟨a, i, hi, rfl⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_univ a,
        mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, hp⟩, rfl⟩⟩)
  have hcard : #S ≤ 2 * j + ∑ a : Fin t, #((range (m a)).filter fun i => x a i ∈ S) := by
    have h1 := (card_le_card hcover).trans (card_union_le _ _)
    have h2 : #((univ : Finset (Fin t)).biUnion
        fun a => ((range (m a)).filter fun i => x a i ∈ S).image (x a)) ≤
        ∑ a : Fin t, #((range (m a)).filter fun i => x a i ∈ S) :=
      card_biUnion_le.trans (sum_le_sum fun a _ => card_image_le)
    omega
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨0, fun _ => 0, isChain_zero _, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    simp at hcard
    omega
  · have : Nonempty (Fin t) := ⟨⟨0, Nat.pos_of_ne_zero ht0⟩⟩
    obtain ⟨a, -, hmax⟩ := (univ : Finset (Fin t)).exists_max_image
      (fun a => #((range (m a)).filter fun i => x a i ∈ S)) univ_nonempty
    have hsum : ∑ b : Fin t, #((range (m b)).filter fun i => x b i ∈ S) ≤
        t * #((range (m a)).filter fun i => x a i ∈ S) := by
      calc ∑ b : Fin t, #((range (m b)).filter fun i => x b i ∈ S)
          ≤ ∑ _b : Fin t, #((range (m a)).filter fun i => x a i ∈ S) :=
            sum_le_sum fun b hb => hmax b hb
        _ = t * #((range (m a)).filter fun i => x a i ∈ S) := by simp
    obtain ⟨φ, hφI, hφmono⟩ := exists_increasing_enum ((range (m a)).filter fun i => x a i ∈ S)
    refine ⟨#((range (m a)).filter fun i => x a i ∈ S), fun i => x a (φ i),
      subseq (hch a) hφmono (fun i hi => mem_range.1 (mem_filter.1 (hφI i hi)).1),
      fun i hi => (mem_filter.1 (hφI i hi)).2, ?_⟩
    have h3 : t * #((range (m a)).filter fun i => x a i ∈ S) ≤
        6 * j * #((range (m a)).filter fun i => x a i ∈ S) := Nat.mul_le_mul_right _ ht
    omega

end RareDistances.ChainSelect
