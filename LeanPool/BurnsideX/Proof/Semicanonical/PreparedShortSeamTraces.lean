/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # A common cut for long marks through a short prepared middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long mark through bounded outer words and a sixteen-free middle
contains a sixteen-period interval starting at the left cut of the middle. -/
theorem bounded_sixteen_free_middle_occurrence_covers_left_cut
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (B P S a : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬ HasLargeRankPower n r κ P) (hS : ¬ HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬ (List.replicate 16 b.toWord).flatten <:+: Q)
    (L u R : List (Fin m × Bool)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hocc : B.toWord = L ++ u ++ R)
    (hlarge : (κ + 16) * a.toWord.length < (u.length : ℚ)) :
    L.length ≤ P.toWord.length ∧
      P.toWord.length + 16 * a.toWord.length ≤ L.length + u.length := by
  have hN : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hBound (A : FreeGroup (Fin m)) (hA : ¬ HasLargeRankPower n r κ A)
      (v : List (Fin m × Bool)) (hv : v <:+: A.toWord) (hvU : v <:+: u) :
      (v.length : ℚ) ≤ κ * a.toWord.length :=
    rank_fractional_infix_length_le_of_bounded n r hN hr κ A a hA ha K v hv
      (hvU.trans hu.isInfix)
  have hOutside : κ * a.toWord.length < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℚ) 16))
      (Nat.cast_nonneg a.toWord.length)).trans_lt hlarge
  have hLeft : P.toWord.length ≤ L.length + u.length := by
    apply le_of_not_gt
    intro hEnd
    have hPword : B.toWord = [] ++ P.toWord ++ (Q ++ S.toWord) := by
      simpa only [List.nil_append, List.append_assoc] using hword
    have hUP := isInfix_of_literal_interval_containment B.toWord L u R [] P.toWord (Q ++ S.toWord)
      hocc hPword (Nat.zero_le _) (by simpa only [List.length_nil, Nat.zero_add] using hEnd.le)
    exact hOutside.not_ge (hBound P hP u hUP (List.infix_refl _))
  have hRight : L.length ≤ P.toWord.length + Q.length := by
    apply le_of_not_gt
    intro hStart
    have hSword : B.toWord = (P.toWord ++ Q) ++ S.toWord ++ [] := by
      simpa only [List.append_nil] using hword
    have hTotal : L.length + u.length + R.length =
        (P.toWord ++ Q).length + S.toWord.length := by
      simpa only [List.length_append] using congrArg List.length (hocc.symm.trans hword)
    have hEnd : L.length + u.length ≤ (P.toWord ++ Q).length + S.toWord.length :=
      (Nat.le_add_right _ R.length).trans hTotal.le
    have hUS := isInfix_of_literal_interval_containment B.toWord L u R (P.toWord ++ Q) S.toWord []
      hocc hSword (by simpa only [List.length_append] using hStart.le) hEnd
    exact hOutside.not_ge (hBound S hS u hUS (List.infix_refl _))
  obtain ⟨x, y, z, hPieces, hxP, hyQ, hzS, hxPosition, _⟩ :=
    exists_positioned_three_intersection B.toWord L u R P.toWord Q S.toWord
      hocc hword hLeft hRight
  have hxB := hBound P hP x hxP (by
    rw [hPieces]
    exact List.infix_append_left.trans List.infix_append_left)
  have hzB := hBound S hS z hzS (hPieces ▸ List.infix_append_right)
  have hyU : y <:+: u := ⟨x, z, hPieces.symm⟩
  have hyNat := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound r hr
    hprev a ha 16 K Q y hQ hyQ (hyU.trans hu.isInfix)
  have hyB : (y.length : ℚ) ≤ 16 * a.toWord.length := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hyNat.le
  have hLen : u.length = x.length + y.length + z.length := by
    rw [hPieces, List.length_append, List.length_append]
  have hParts := hlarge
  rw [add_mul, hLen, Nat.cast_add, Nat.cast_add] at hParts
  have hStart : L.length ≤ P.toWord.length := by
    apply le_of_not_gt
    intro hBefore
    have hZero : x.length = 0 := by
      rw [max_eq_left hBefore.le] at hxPosition
      exact Nat.add_left_cancel (hxPosition.trans (Nat.add_zero _).symm)
    rw [hZero, Nat.cast_zero, zero_add] at hParts
    apply hParts.not_ge
    rw [add_comm (κ * (a.toWord.length : ℚ))]
    exact add_le_add hyB hzB
  have hWithin : 16 * a.toWord.length ≤ y.length + z.length := by
    have hEnough : 16 * (a.toWord.length : ℚ) < (y.length : ℚ) + z.length := by
      apply lt_of_add_lt_add_left (a := κ * (a.toWord.length : ℚ))
      rw [← add_assoc]
      exact hParts.trans_le (add_le_add (add_le_add hxB le_rfl) le_rfl)
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hEnough.le
  rw [max_eq_right hStart] at hxPosition
  refine ⟨hStart, ?_⟩
  calc
    _ ≤ P.toWord.length + (y.length + z.length) := Nat.add_le_add_left hWithin _
    _ = L.length + u.length := by rw [← hxPosition, hLen]; simp only [Nat.add_assoc]

end BurnsideX.Proof
