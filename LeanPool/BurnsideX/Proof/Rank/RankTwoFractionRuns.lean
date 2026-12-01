/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows

/-! # Rank-two relator fractions already satisfy the rank-one run bound -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The universal cyclic fifteenth-power exclusion in the rank-two relator
definition forbids fifteen equal letters in ANY repetition of its root.
If the root is shorter than fifteen letters, nonconstancy handles the case
that the displayed run would span more than one root. -/
theorem rankTwo_fraction_mem_canonicalWords_one {m : ℕ} (n : ℕ)
    (hn : Odd n) (hbound : 491 ≤ n) (a U : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n 2) (K : ℕ)
    (hu : U.toWord <:+: (List.replicate K a.toWord).flatten) :
    U ∈ canonicalWords n 1 := by
  obtain ⟨b, _, _, hpow, _, hperiods⟩ := (mem_relators_two_iff n (a ^ n)).mp ha
  have hab : a = b := pow_left_injective (by omega : n ≠ 0) hpow
  rw [← hab] at hperiods
  have haprim := (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).1
  have hnot := relator_not_mem_earlier_of_definition n 2 (by omega) (by omega) (a ^ n) ha
  have hnotOne : a ^ n ∉ (⋃ j ≤ 1, relators n j) := hnot
  have hnonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a haprim hnotOne
  apply (canonicalWords_one_iff n hn U).mpr
  intro i bit k hrun
  by_contra hlarge
  have h15k : 15 ≤ k := by omega
  have hpre : List.replicate 15 (i, bit) <+: List.replicate k (i, bit) := by
    refine ⟨List.replicate (k - 15) (i, bit), ?_⟩
    rw [← List.replicate_add, show 15 + (k - 15) = k by omega]
  have h15 : List.replicate 15 (i, bit) <:+:
      (List.replicate K a.toWord).flatten := (hpre.isInfix.trans hrun).trans hu
  by_cases hlen : 15 ≤ a.toWord.length
  · let d : FreeGroup (Fin m) := FreeGroup.mk [(i, bit)]
    have hdword : d.toWord = [(i, bit)] := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
    have hdcyc : FreeGroup.IsCyclicallyReduced d.toWord := by
      rw [hdword]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have hdne : d ≠ 1 := by
      intro heq
      have hz := congrArg FreeGroup.toWord heq
      simp only [hdword, FreeGroup.toWord_one, List.cons_ne_nil] at hz
    have hpower : (List.replicate 15 d.toWord).flatten <:+:
        (List.replicate K a.toWord).flatten := by
      simpa only [hdword, List.flatten_replicate_singleton] using h15
    have hcyclic := isCyclicPowerSubword_of_infix_repetitions K hpower
      (by simpa only [hdword, List.flatten_replicate_singleton, List.length_replicate] using hlen)
    exact hperiods d hdcyc hdne hcyclic
  · have hshort := constant_run_overlap_lt_period a.toWord
      (List.replicate 15 (i, bit)) K 15 (i, bit) hnonconstant h15 (List.infix_refl _)
    simp only [List.length_replicate] at hshort
    omega

end BurnsideX.Proof
