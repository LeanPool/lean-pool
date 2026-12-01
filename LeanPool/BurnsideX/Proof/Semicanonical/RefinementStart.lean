/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedTurn
public import LeanPool.BurnsideX.Proof.Turns.LeftmostLarge
public import LeanPool.BurnsideX.Proof.Turns.Measured
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementBounds

/-! # The first step of the sharper left-to-right normalization -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Start the refinement by turning the first occurrence above θ. The
output stays in the κ+31 band, the prefix through its complementary occurrence
is θ+31-bounded, and that complementary occurrence itself lies below θ.
Thus the initial passed prefix and the actual inverse turn are constructed. -/
theorem exists_initial_semicanonical_refinement_state (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ θ : ℚ) (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hθκ : θ ≤ κ)
    (hκhi : κ ≤ (n - 46 : ℕ)) (hκmax : κ ≤ (n : ℚ) - 108) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hbounded : ¬HasLargeRankPower n r κ A)
    (hlarge : HasLargeRankPower n r θ A) :
    ∃ B : FreeGroup (Fin m), ∃ P X v' Y S M v T : List (Fin m × Bool),
    ∃ s b : FreeGroup (Fin m),
      SemicanonicalRefinementHypotheses m n r θ κ B P X v' Y S M v T s b ∧
      IsRankTurnAtLeast n r θ A B := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hθ16 : (16 : ℚ) ≤ θ := by linarith only [hnQ, hθ]
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure, hleft⟩ :=
    hlarge.exists_leftmost_maximal_occurrence m n hm hn hbound r hr hprev θ hθ16 A
  have hsmall := hmax.length_le_of_not_hasLargeRankPower n r (by omega) hr κ A L u R a ha K hu
      hbounded
  have hhi : u.length ≤ (n - 46) * a.toWord.length := by
    have hq := hsmall.trans (mul_le_mul_of_nonneg_right hκhi (Nat.cast_nonneg a.toWord.length))
    exact_mod_cast hq
  have hleftκ : ¬HasLargeRankPower n r κ (FreeGroup.mk L) := fun hx => hleft (hx.mono_threshold hθκ)
  have hrightκ : ¬HasLargeRankPower n r κ (FreeGroup.mk R) := by
    apply not_hasLargeRankPower_of_infix hbounded
    rw [FreeGroup.toWord_mk, hmax.reduced_parts.2.2.reduce_eq]
    exact ⟨L ++ u, [], by simpa only [List.append_nil] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1.symm⟩
  obtain ⟨B, M, v, T, b, J, hturn, hforward, hboundedB, hmaxB, hb, hv, hblen, hlower, hcomplement,
      _, hprefix, hgeometry⟩ :=
    exists_bounded_long_rank_turn m n hm hn hbound r hr hprev κ θ hθ hθκ A a hA ha L u R K hmax hu
      hleftκ hrightκ hmeasure.le hhi
  have hmeasured : IsRankTurnAtLeast n r θ A B := (isRankTurnAtLeast_iff n r θ A B).mpr
    ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure.le, hforward⟩
  have hsmall' : (u.length : ℚ) ≤ (κ + 31) * a.toWord.length := hsmall.trans
    (mul_le_mul_of_nonneg_right (by linarith : κ ≤ κ + 31) (Nat.cast_nonneg _))
  obtain ⟨hcompLong, hcompShort⟩ := refinement_complement_bounds n a.toWord.length u.length v.length
    hbound θ κ hθ hκmax hsmall' hlower hcomplement
  obtain ⟨P, X, v', Y, S, s, I, hwordB, _, _, htailBound, hs, hseed, hseedLong, hstart, hend, hX,
      hY⟩ := hgeometry
  refine ⟨B, P, X, v', Y, S, M, v, T, s, b, ?_, hmeasured⟩
  exact {
    canonical := hturn.mem_canonicalWords (hprev (r - 1) le_rfl)
    bounded := hboundedB
    word := hwordB
    tail_bounded := htailBound
    seed_relator := hs
    seed_fractional := ⟨I, hseed⟩
    seed_long := hseedLong
    maximal := hmaxB
    relator := hb
    fractional := ⟨J, hv⟩
    long := by simpa only [hblen] using hcompLong
    short := by simpa only [hblen] using hcompShort.le
    seed_start := hstart
    seed_end := hend
    passed := hprefix θ hθ hleft
    left_free := hX
    right_free := hY }

end BurnsideX.Proof
