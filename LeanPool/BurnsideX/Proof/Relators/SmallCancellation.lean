/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Nesting

/-!
# Small cancellation from earlier-rank core hypotheses

The new rank's overlap laws use only core hypotheses at smaller ranks.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The cross-rank part of IH 5. A long common prefix would carry a new inner
period of the later root into the earlier root, contradicting its defining
non-nesting condition. The rank-two case uses its stronger universal power
exclusion, rather than the paper's misindexed predecessor corollary. -/
theorem relators_different_rank_smallCancellation (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i r : ℕ)
    (hi : 1 ≤ i) (hir : i < r)
    (hcore : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (x y : FreeGroup (Fin m)) (hx : x ^ n ∈ relators n i) (hy : y ^ n ∈ relators n r)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < 2 * y.toWord.length := by
  have hnpos : 0 < n := by omega
  obtain ⟨hxprim, hxcyc⟩ := root_properties_of_pow_mem_relators n i hnpos hi x hx
  obtain ⟨hyprim, hycyc⟩ := root_properties_of_pow_mem_relators n r hnpos (by omega) y hy
  have hynot := relator_not_mem_earlier_of_definition n r hnpos (by omega) (y ^ n) hy
  have hxy : x ≠ y := by
    intro hxy
    exact hynot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega,
      by simpa only [hxy] using hx⟩⟩)
  have hcommon := common_prefix_length_lt_of_distinct_primitives x y hxprim hyprim hxcyc hycyc
    hxy n hnpos c hcx hcy
  by_cases hi₁ : i = 1
  · subst i
    obtain ⟨a, halen, hpow⟩ := (mem_relators_one_iff n (x ^ n)).mp hx
    have hxa : x = a := pow_left_injective (by omega : n ≠ 0) hpow
    have hxlen : x.toWord.length = 1 := by rw [hxa]; exact halen
    simp only [hxlen, Nat.gcd_one_left] at hcommon
    omega
  · have hi₂ : 2 ≤ i := by omega
    have hsum : c.length < x.toWord.length + y.toWord.length := hcommon.trans_le (Nat.sub_le _ _)
    by_contra hlong
    have hlong' : 2 * y.toWord.length ≤ c.length := le_of_not_gt hlong
    have hlenxy : y.toWord.length < x.toWord.length := by omega
    have hycan := cyclicallyCanonical_of_pow_mem_relators n r hnpos (by omega) y hy
    have hycanlow : IsCyclicallyCanonical n (i - 1) y :=
      hycan.mono_rank_of_core hcore (by omega)
    have hynotlow : y ^ n ∉ (⋃ j ≤ i, relators n j) := by
      intro hearly
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
      obtain ⟨hji, hyj⟩ := Set.mem_iUnion.mp hj
      exact hynot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hyj⟩⟩)
    have hYY : y.toWord ++ y.toWord <+: (y ^ n).toWord := by
      rw [word_pow_of_cyclicallyReduced y hycyc n]
      have heq : (List.replicate 2 y.toWord).flatten = y.toWord ++ y.toWord := by
        simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil]
      have hp := flatten_replicate_prefix y.toWord (show 2 ≤ n by omega)
      rw [heq] at hp
      exact hp
    have hYYc : y.toWord ++ y.toWord <+: c :=
      List.prefix_of_prefix_length_le hYY hcy (by simpa only [List.length_append, two_mul] using
          hlong')
    have hYYx : y.toWord ++ y.toWord <+: (List.replicate n x.toWord).flatten := by
      rw [← word_pow_of_cyclicallyReduced x hxcyc n]
      exact hYYc.trans hcx
    have htransfer (a : FreeGroup (Fin m)) (hsub : IsCyclicPowerSubword a y) :
        IsCyclicPowerSubword a x := by
      obtain ⟨k, hocc⟩ := (isCyclicPowerSubword_iff a y).mp hsub
      have hlen := hocc.length_le
      rw [List.length_rotate] at hlen
      exact isCyclicPowerSubword_of_infix_repetitions n
        (hsub.power_isInfix_double.trans hYYx.isInfix) (hlen.trans hlenxy.le)
    by_cases hiEq : i = 2
    · subst i
      obtain ⟨a, ha, hacyc, _, hasub⟩ := exists_low_rank_relator_cyclicPowerSubword
        m n hm hn hbound (hcore 1 (by omega)) y hyprim hycanlow hynotlow
      obtain ⟨b, _, _, hpow, _, hperiods⟩ := (mem_relators_two_iff n (x ^ n)).mp hx
      have hxb : x = b := pow_left_injective (by omega : n ≠ 0) hpow
      rw [← hxb] at hperiods
      exact hperiods a hacyc ha.ne_one (htransfer a hasub)
    · obtain ⟨a, ha, hacyc, harel, hasub⟩ := exists_rank_relator_cyclicPowerSubword
        m n hm hn hbound i (by omega) (hcore (i - 1) (by omega)) y hyprim hycanlow hynotlow
      exact not_cyclicPowerSubword_of_same_relator_rank n i hnpos hi a x harel hx
        (htransfer a hasub)

/-- Both clauses of IH 5 assembled before assuming any new-rank core laws. -/
theorem relators_smallCancellation_of_core (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    (hcore : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r)
    (x y : FreeGroup (Fin m)) (hx : x ^ n ∈ relators n i) (hy : y ^ n ∈ relators n r)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    (i < r → c.length < 2 * y.toWord.length) ∧
      (i = r → x ≠ y → x.toWord.length ≤ y.toWord.length →
        c.length < min (16 * x.toWord.length) (2 * y.toWord.length)) := by
  constructor
  · intro hlt
    exact relators_different_rank_smallCancellation m n hm hn hbound i r hi hlt hcore x y hx hy c
        hcx hcy
  · intro heq hxy hlen
    subst i
    exact relators_same_rank_smallCancellation n r (by omega) hi x y hx hy hxy hlen c hcx hcy

end BurnsideX.Proof
