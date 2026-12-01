/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.AdjacentFree
public import LeanPool.BurnsideX.Proof.Word.CapCharge
public import LeanPool.BurnsideX.Proof.Semicanonical.CyclicPieceIntersectionMass

/-! # Ranked periodic occurrences meeting adjacent pieces -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open Burnside495
open Finset

section

variable {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {r : ℕ} (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
include hm hn hbound hr hprev hdata

private theorem free_piece_support (P Q R : List (Fin m × Bool)) (hword : A.toWord = P ++ Q ++ R)
    (hFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r → ¬(List.replicate 15 b.toWord).flatten
        <:+: Q) :
    (∀ p ∈ s, intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
       P.length (P.length + Q.length) < 15 * p.2.toWord.length) ∧
    (s.filter (fun p => 0 < intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
       P.length (P.length + Q.length))).card ≤ 2 := by
  classical
  have short (p) (hp : p ∈ s) : intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
      P.length (P.length + Q.length) < 15 * p.2.toWord.length := by
    obtain ⟨hmax, hb, K, hw, _⟩ := hdata p hp
    exact rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev p.2 hb K 15
      (Nat.zero_lt_succ 14) A.toWord p.1.1 p.1.2.1 p.1.2.2 P Q R
      ((isMaximalRankOccurrence_iff n r A _ _ _).mp hmax).2.1 hword hw hFree
  refine ⟨short, ?_⟩
  apply long_cut_families_card_le_two m n hm hn hbound r hprev A P.length (P.length + Q.length)
  · intro p hp
    obtain ⟨hmax, hb, K, hw, _⟩ := hdata p (mem_filter.mp hp).1
    exact ⟨hmax, hb, K, hw⟩
  · intro p hp
    have h := (mem_filter.mp hp).2
    unfold intersection at h
    omega
  · intro p hp
    have hs := (mem_filter.mp hp).1
    have hs' := short p hs
    unfold intersection at hs'
    have h := (mem_filter.mp hp).2
    unfold intersection at h
    have hlen : 47 * p.2.toWord.length ≤ p.1.2.1.length := by
      exact_mod_cast (hdata p hs).2.2.choose_spec.2
    omega

private theorem actual_maximal_rank_overlap (p q : (List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)) × FreeGroup (Fin m)) :
    p ∈ s → q ∈ s → p ≠ q →
    intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
      q.1.1.length (q.1.1.length + q.1.2.1.length) < 16 * p.2.toWord.length ∧
    intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
      q.1.1.length (q.1.1.length + q.1.2.1.length) < 16 * q.2.toWord.length := by
  revert p q
  rintro ⟨⟨L,u,R'⟩,a⟩ ⟨⟨M,v,T⟩,b⟩ hi hj hij
  obtain ⟨hmax, ha, K, hka, hlen⟩ := hdata _ hi
  obtain ⟨hmax', hb, J, hjb, _⟩ := hdata _ hj
  change u <+: _ at hka
  change v <+: _ at hjb
  have hab : ¬(L = M ∧ u = v ∧ R' = T) := by
    rintro ⟨rfl,rfl,rfl⟩
    have h47 : 47 * a.toWord.length ≤ u.length := by exact_mod_cast hlen
    have heq := eq_of_aligned_rank_periods_long n r ((Nat.le_add_right 16 475).trans hbound)
      hr a b ha hb u K J hka hjb ((Nat.mul_le_mul_right _ (Nat.le_add_right 16 31)).trans h47)
    exact hij (heq ▸ rfl)
  exact maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    A L u R' M v T hmax hmax' hab a b ha hb K J hka hjb

/-- Joint cap accounting at the actual left cut of a short complement. -/
theorem rank_left_cap_residual_mass_le_78 (P Q R : List (Fin m × Bool))
    (hword : A.toWord = P ++ Q ++ R) (hQ : Q ≠ [])
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 15 b.toWord).flatten <:+: Q)
    (u : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)) → ℚ)
    (hu : ∀ p ∈ s, u p ≤ 47 ∧ u p ≤ (↑(P.length - p.1.1.length) : ℚ) / p.2.toWord.length)
    (hPos : ∀ p ∈ s, P.length < p.1.1.length + p.1.2.1.length) :
    s.sum u +
       (∑ p ∈ s, (↑(intersection p.1.1.length (p.1.1.length + p.1.2.1.length)
         P.length (P.length + Q.length)) : ℚ) / p.2.toWord.length) ≤ 78 := by
  classical
  have hn16 := (Nat.le_add_right 16 475).trans hbound
  have hnPos := (Nat.zero_lt_succ 15).trans_le hn16
  have hPeriod (p) (hp : p ∈ s) : 0 < p.2.toWord.length :=
    List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r hnPos hr p.2 (hdata p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
  obtain ⟨hshort,hcard⟩ :=
    free_piece_support hm hn hbound hr hprev A s hdata P Q R hword hfree
  apply outside_cap_family_charge s (fun p => p.1.1.length)
    (fun p => p.1.1.length + p.1.2.1.length) (fun p => p.2.toWord.length) u
    P.length (P.length + Q.length) (Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hQ)) hPeriod
  · intro p hp
    rw [Nat.add_sub_cancel_left]
    exact (Nat.cast_le (α := ℚ)).mp (by rw [Nat.cast_mul]; exact (hdata p hp).2.2.choose_spec.2)
  · intro p hp
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hPeriod p hp))).mpr
      (by
        change (↑(intersection _ _ _ _) : ℚ) ≤ (↑(15 : ℕ) : ℚ) * _
        rw [← Nat.cast_mul]
        exact Nat.cast_le.mpr (hshort p hp).le)
  · intro p hp q hq hne
    exact actual_maximal_rank_overlap hm hn hbound hr hprev A s hdata p q hp hq hne
  · exact hu
  · intro p hp hcross
    have hno : ¬p.1.1.length < P.length := fun h => hcross ⟨h,hPos p hp⟩
    exact (hu p hp).2.trans (by rw [Nat.sub_eq_zero_of_le (le_of_not_gt hno), Nat.cast_zero,
        zero_div])
  · convert hcard using 1
    congr 1
    apply Finset.filter_congr
    intro p hp
    exact (Nat.sub_pos_iff_lt).symm


theorem rank_adjacent_free_mass (P U V R : List (Fin m × Bool))
    (hword : A.toWord = P ++ (U ++ V) ++ R)
    (hU : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r → ¬(List.replicate 15 b.toWord).flatten
        <:+: U)
    (hV : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r → ¬(List.replicate 15 b.toWord).flatten
        <:+: V) :
    (∑ p ∈ s, (intersection p.1.1.length (p.1.1.length + p.1.2.1.length) P.length
      (P.length + (U ++ V).length) : ℚ) / p.2.toWord.length) ≤ 46 := by
  classical
  obtain ⟨hsU, hcU⟩ := free_piece_support hm hn hbound hr hprev A s hdata P U (V ++ R)
    (by simpa only [List.append_assoc] using hword) hU
  obtain ⟨hsV, hcV⟩ := free_piece_support hm hn hbound hr hprev A s hdata (P ++ U) V R
    (by simpa only [List.append_assoc] using hword) hV
  simp only [List.length_append, Nat.add_assoc] at hsV hcV ⊢
  apply adjacent_free_mass s (fun p => p.1.1.length) (fun p => p.1.1.length + p.1.2.1.length)
    (fun p => p.2.toWord.length) P.length (P.length + U.length) (P.length + (U.length + V.length))
    (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · intro i hi
    exact List.length_pos_iff.mpr (fun h => (root_properties_of_pow_mem_relators n r
      ((Nat.zero_lt_succ 490).trans_le hbound) hr i.2 (hdata i hi).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  · intro i hi
    rw [Nat.add_sub_cancel_left]
    exact_mod_cast (hdata i hi).2.2.choose_spec.2
  · exact fun i hi => ⟨hsU i hi, hsV i hi⟩
  · intro i hi j hj hne
    exact actual_maximal_rank_overlap hm hn hbound hr hprev A s hdata i j hi hj hne
  · exact hcU
  · exact hcV

end
end BurnsideX.Proof
