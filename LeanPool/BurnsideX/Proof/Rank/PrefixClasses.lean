/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProlongationObstruction

/-! # Quotient classes determine positions in an earlier canonical word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two literal prefixes of one canonical word with the same rank-quotient
class are equal. Otherwise their nonempty difference is a quotient-trivial
subword, contradicting IH 9. This identifies positions, not just letters. -/
theorem RankCoreHypotheses.eq_of_prefixes_of_coset_eq {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n i) (P Q : List (Fin m × Bool))
    (hP : P <+: A.toWord) (hQ : Q <+: A.toWord)
    (hcoset : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (FreeGroup.mk P) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (FreeGroup.mk Q)) : P =
          Q := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have oriented (P Q : List (Fin m × Bool)) (hP : P <+: A.toWord) (hQ : Q <+: A.toWord)
      (hlen : P.length ≤ Q.length) (heq : f (FreeGroup.mk P) = f (FreeGroup.mk Q)) : P = Q := by
    obtain ⟨w, hw⟩ := List.prefix_of_prefix_length_le hP hQ hlen
    have hsub : w <:+: A.toWord := List.infix_append_right.trans
      ((show P ++ w <+: A.toWord from by simpa only [hw] using hQ).isInfix)
    have hzero : f (FreeGroup.mk w) = 1 := by
      apply mul_left_cancel (a := f (FreeGroup.mk P))
      calc
        f (FreeGroup.mk P) * f (FreeGroup.mk w) = f (FreeGroup.mk Q) := by
          rw [← map_mul, FreeGroup.mul_mk, hw]
        _ = f (FreeGroup.mk P) * 1 := by rw [heq, mul_one]
    have hwNil : w = [] := by
      by_contra hnot
      exact hcore.literal_infix_quotient_ne_one A hA w hnot hsub hzero
    simpa only [hwNil, List.append_nil] using hw
  by_cases hlen : P.length ≤ Q.length
  · exact oriented P Q hP hQ hlen hcoset
  · exact (oriented Q P hQ hP (by omega) hcoset.symm).symm

end BurnsideX.Proof
