/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneClosure
public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # The rank-one bases for relator fragments and their two canonical sides -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A word of total length at most the balanced run bound is rank-one
canonical, independently of its arrangement of signed letters. -/
theorem canonicalWords_one_of_length_le {m : ℕ} (n : ℕ) (hn : Odd n)
    (U : FreeGroup (Fin m)) (hlen : U.toWord.length ≤ n / 2) :
    U ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn U).mpr
  intro i c k hrun
  have h := hrun.length_le
  rw [List.length_replicate] at h
  exact h.trans hlen

/-- At rank one either the given relator prefix is balanced, or its
complement is balanced. Current quotient classification identifies the
second representative with the inverse complement. -/
theorem rankOne_relator_prefix_image_cases {m : ℕ} (n : ℕ) (hn : Odd n)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n 1)
    (hword : R.toWord = U.toWord ++ V.toWord) :
    rankCanonicalForm n 1 U = U ∨ rankCanonicalForm n 1 U = V⁻¹ := by
  obtain ⟨a, halen, hRpow⟩ := (mem_relators_one_iff n R).mp hR
  have hcyc : FreeGroup.IsCyclicallyReduced a.toWord := by
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp halen
    rw [hc]
    exact FreeGroup.IsCyclicallyReduced.singleton
  have hRlen : R.toWord.length = n := by
    rw [hRpow, word_pow_of_cyclicallyReduced a hcyc n]
    simp only [PowerRemainder.length_flatten_replicate, halen, Nat.mul_one]
  have htotal := congrArg List.length hword
  simp only [hRlen, List.length_append] at htotal
  by_cases hU : U.toWord.length ≤ n / 2
  · exact Or.inl (rankOne_fixed n hn U (canonicalWords_one_of_length_le n hn U hU))
  have hV : V ∈ canonicalWords n 1 :=
    canonicalWords_one_of_length_le n hn V (by omega)
  have hRgroup : R = U * V := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ 1, relators (m := m) n j))
  have hmem : R ∈ Subgroup.normalClosure (⋃ j ≤ 1, relators n j) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨le_rfl, hR⟩⟩)
  have hprod : f U * f V = 1 := by
    rw [← map_mul, ← hRgroup]
    exact (QuotientGroup.eq_one_iff R).mpr hmem
  have hquot : f U = f V⁻¹ := by
    have h := congrArg (fun z => z * (f V)⁻¹) hprod
    rw [map_inv]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, one_mul] using h
  have hcan := (rankOne_classify n hn U V⁻¹).mpr hquot
  exact Or.inr (hcan.trans (by rw [rankOne_inv n hn, rankOne_fixed n hn V hV]))

/-- A fragment of a rank-one relator is one-bounded at every later rank:
a later primitive root is nonconstant, so a constant trace is shorter than
one period even across its cyclic cut. -/
theorem not_hasLargeRankPower_rankOne_relator_fragment {m : ℕ} (n s : ℕ)
    (hn : 0 < n) (hs : 2 ≤ s) (R U : FreeGroup (Fin m))
    (hR : R ∈ relators n 1) (hU : U.toWord <:+: R.toWord) :
    ¬HasLargeRankPower n s 1 U := by
  obtain ⟨a, halen, hRpow⟩ := (mem_relators_one_iff n R).mp hR
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp halen
  have hcyc : FreeGroup.IsCyclicallyReduced a.toWord := by
    rw [hc]
    exact FreeGroup.IsCyclicallyReduced.singleton
  have hRword : R.toWord = List.replicate n c := by
    rw [hRpow, word_pow_of_cyclicallyReduced a hcyc n, hc,
      List.flatten_replicate_singleton]
  intro hlarge
  obtain ⟨b, hb, _, hrel, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s 1 U).mp hlarge
  have hnot := relator_not_mem_earlier_of_definition n s hn (by omega) (b ^ n) hrel
  have hnon : ∀ d : Fin m × Bool, b.toWord ≠ List.replicate b.toWord.length d :=
    primitive_word_not_constant_of_pow_absent n (s - 1) (by omega) b hb hnot
  have hrun : u <:+: List.replicate n c := by rw [← hRword]; exact hu.trans hU
  have hlen := constant_run_overlap_lt_period b.toWord u K n c hnon hperiod hrun
  have hlenQ : (u.length : ℚ) < (b.toWord.length : ℚ) := by exact_mod_cast hlen
  simp only [one_mul] at hlong
  exact (lt_asymm hlong hlenQ)

end BurnsideX.Proof
