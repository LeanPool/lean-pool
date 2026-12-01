/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationShortComplement
public import LeanPool.BurnsideX.Proof.Turns.LongComplementLocalShape
public import LeanPool.BurnsideX.Proof.Turns.NearComplementLength

/-! # The remaining local preparation cuts when fewer than fifteen periods remain -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Split the near-complement range by the actual raw remainder. The long
negative case has two constructed triangles and a retained middle. Only
the genuinely short or empty complement needs the next geometric ingredient;
both cases preserve the original seam and rank-two shape requirements. -/
theorem exists_near_rank_preparation_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (hP : P.toWord = L ++ x) (hS : S.toWord = y ++ R)
    (hsplit : u = x ++ Q.toWord ++ y) (hx : x ≠ []) (hy : y ≠ [])
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hshort : k < n + 15) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  by_cases hhi : u.length ≤ (n - 30) * a.toWord.length
  · have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hnum : (15 : ℚ) ≤ κ + 46 := by linarith only [hnQ, hmin]
    have hlo : 15 * a.toWord.length ≤ u.length := by
      have h := (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)).trans
          hmeasure.le
      exact_mod_cast h
    exact exists_long_complement_rank_turn_local_shape m n hm hn hbound s (by omega)
      hprev C a hstate.canonical L u R hmark ha K hu k b hb hbshort hdecomp hlo hhi
  · have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
    have hane : a.toWord ≠ [] := fun hz =>
      hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
    have hupper : u.length < (n + 15) * a.toWord.length := by
      have hlen := congrArg List.length hdecomp
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n + 15 by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hcomplement := near_relator_complement_length_lt_thirty
      a hroot.2 hane n K (by omega) u hu (by omega) hupper
    exact exists_short_complement_rank_preparation_local_shape m n hm hn hbound s hs
      hprev κ hmin hmax A B p₀ q₀ X C P Q S U V hA hB hsmallA hsmallB hstate
        L u R x y a K hmark ha hu hmeasure hP hS hsplit hx hy k b hb hbshort hdecomp hshort
            hcomplement

end BurnsideX.Proof
