/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedReplacement
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence

/-! # A bounded retained complement bounds the entire turn output -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If the maximal prolongation of the retained sixteen-period complement
is κ-bounded, so is every output occurrence up to the 31-period neighbour
allowance. The argument uses the proved noncentral intersection estimate. -/
theorem not_hasLargeRankPower_of_bounded_retained_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 0 ≤ κ) (B P S a c : FreeGroup (Fin m))
    (X v Y L₀ v₀ R₀ : List (Fin m × Bool))
    (hword : B.toWord = P.toWord ++ X ++ v ++ Y ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r) (K I : ℕ)
    (hv : v <+: (List.replicate K a.toWord).flatten)
    (hv₀ : v₀ <+: (List.replicate I c.toWord).flatten)
    (hvlong : 16 * a.toWord.length ≤ v.length)
    (hmax₀ : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (hstart : L₀.length ≤ P.toWord.length + X.length)
    (hend : P.toWord.length + X.length + v.length ≤ L₀.length + v₀.length)
    (hcentral : (v₀.length : ℚ) ≤ κ * c.toWord.length)
    (hX : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: X)
    (hY : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Y) :
    ¬HasLargeRankPower n r (κ + 31) B := by
  intro hbad
  obtain ⟨L, u, R, b, J, hmax, hb, hu, hlarge⟩ := hbad.exists_maximal_occurrence
    m n hm hn hbound r hr hprev (κ + 31) (by linarith) B
  by_cases heq : L = L₀ ∧ u = v₀ ∧ R = R₀
  · have hlong : 16 * b.toWord.length ≤ u.length := by
      have hq : (16 : ℚ) * b.toWord.length ≤ u.length :=
        (mul_le_mul_of_nonneg_right (by linarith : (16 : ℚ) ≤ κ + 31) (Nat.cast_nonneg _)).trans
            hlarge.le
      exact_mod_cast hq
    have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr b c hb hc u J I hu
      (by simpa only [heq.2.1] using hv₀) hlong
    have hsmall : (u.length : ℚ) ≤ κ * b.toWord.length := by simpa only [heq.2.1,
        hroot] using hcentral
    have hd : (0 : ℚ) ≤ b.toWord.length := Nat.cast_nonneg _
    rw [add_mul] at hlarge
    linarith only [hlarge, hsmall, hd]
  · have hgeometry := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
      B P.toWord X v Y S.toWord L u R L₀ v₀ R₀ hword hmax hmax₀ heq a b ha hb K J hv hu
      hvlong hstart hend hX hY
    have hsmall := fractional_occurrence_lt_of_nonspanning_middle n r (by omega) hr κ 31 (by omega)
      B P S b (X ++ v ++ Y) L u R (by simpa only [List.append_assoc] using hword) hP hS hb J hu
      ((isMaximalRankOccurrence_iff n r B L u R).mp hmax).2.1
      (by simpa only [List.length_append, Nat.add_assoc] using hgeometry.1)
      (by simpa only [List.length_append, Nat.add_assoc] using hgeometry.2)
    exact hlarge.not_ge hsmall.le

end BurnsideX.Proof
