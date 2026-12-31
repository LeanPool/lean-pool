/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.ProcyclicImage

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Crude bound for the class number by degree and discriminant. -/

@[expose] public section

namespace GRH

open NumberField Ideal Module Set Real Nat

/-- The class number of a number field F of degree n over ℚ is at most (2ⁿ |disc F|)^{n+1}. -/
lemma classNumber_le F [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1) := by
  have {B} (n : Ioc 0 B) := (span {(n : 𝓞 F)}).absNorm_ne_zero_iff.1 (by aesop)
  grw [classNumber, ← card_eq_fintype_card, (card_le_card_of_surjective (fun x ↦ .mk0
    ⟨span {↑x.1, x.2.out}, by simp; grind⟩) fun C ↦ ?_).trans_eq (@card_sigma _ _ _ this),
    Finset.sum_le_sum fun n _ ↦ by
      simpa only [Ideal.absNorm_eq_natCard] using
        (absNorm_span_natCast (S := 𝓞 F) n.val).trans_le
          (pow_le_pow_left₀ (Nat.zero_le _) n.property.2 (finrank ℤ (𝓞 F)))]
  · simpa [RingOfIntegers.rank] using pow_succ'.ge
  · obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
    have := absNorm_pos_of_nonZeroDivisors I
    cases IsDedekindDomain.exists_sup_span_eq I.val.span_singleton_absNorm_le (by aesop)
    use ⟨⟨_, this, ?_⟩, ‹𝓞 F›⟩
    · simp_all [← comap_map_quotientMk, span_insert]
    · rify
      grw [hI]
      unfold minkowskiNormBound
      grw [factorial_le_pow, ← two_le_pi, sqrt_le_self_iff.2 (mod_cast by grind)]
      ring_nf
      bound [InfinitePlace.card_add_two_mul_card_eq_rank F]

end GRH
