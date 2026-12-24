/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarSquares
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Contents
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwentyFinal

/-!
# Content moments of the full stars

On a Specht module the first two star sums act by explicit scalars. Adding one
label increases the sum of squares by three times a Jucys–Murphy square minus
the number of preceding labels.
-/

public section

namespace Lieb.Tableau

open Equiv Finset

variable {n k : ℕ}

/-- The first `k` labels. -/
@[expose] def headLabels (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

theorem headLabels_union_tail (n k : ℕ) : headLabels n k ∪ tailLabels n k = univ := by
  ext i
  simp only [headLabels, tailLabels, mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact lt_or_ge _ _

theorem headLabels_disjoint_tail (n k : ℕ) : Disjoint (headLabels n k) (tailLabels n k) :=
  disjoint_left.2 fun _ hi hj => (not_lt.2 (mem_filter.1 hj).2) (mem_filter.1 hi).2

theorem headLabels_eq_map (hk : k ≤ n) :
    headLabels n k = univ.map (Fin.castLEEmb hk) := by
  ext i
  rw [headLabels, mem_filter, mem_map]
  constructor
  · exact fun h => ⟨⟨i, h.2⟩, mem_univ _, Fin.ext rfl⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨mem_univ _, j.isLt⟩

theorem card_headLabels (hk : k ≤ n) : (headLabels n k).card = k := by
  rw [headLabels_eq_map hk, card_map, card_univ, Fintype.card_fin]

theorem headLabels_self (n : ℕ) : headLabels n n = univ := by
  ext i
  simp [headLabels]

theorem headLabels_succ (hk : k < n) :
    headLabels n (k + 1) = insert ⟨k, hk⟩ (headLabels n k) := by
  ext i
  simp only [headLabels, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem starSq_headLabels_succ (hk : k < n) :
    starSq (headLabels n (k + 1)) = starSq (headLabels n k) + 3 * jucysMurphy n ⟨k, hk⟩ ^ 2 -
      (k : ℂ) • 1 := by
  rw [headLabels_succ hk, starSq_insert (by simp [headLabels]), card_headLabels hk.le]
  rfl

/-- Eigenvalue of the sum of the squared full stars. -/
@[expose] noncomputable def starSqValue (p : Nat.Partition n) : ℝ :=
  3 * contentSq p - n * ((n : ℝ) - 1) / 2

theorem starSqValue_add_box (q : Nat.Partition k) (r : Nat.Partition (k + 1))
    {x : ℕ × ℕ} (hx : x ∉ (YoungDiagram.ofPartition q).cells)
    (hr : (YoungDiagram.ofPartition r).cells = insert x (YoungDiagram.ofPartition q).cells) :
    (starSqValue r : ℂ) = starSqValue q + 3 * ((contentSum r : ℂ) - contentSum q) ^ 2 - k := by
  rw [← Int.cast_sub, contentSum_sub_contentSum_of_cells_eq_insert q r hx hr, starSqValue,
    starSqValue, contentSq, contentSq, hr, sum_insert hx]
  push_cast
  ring

theorem starSq_headLabels_mul_proj (hk : k ≤ n) (p : Nat.Partition k) :
    starSq (headLabels n k) * proj hk p = (starSqValue p : ℂ) • proj hk p := by
  induction k with
  | zero =>
    have h0 : (YoungDiagram.ofPartition p).cells = ∅ :=
      card_eq_zero.1 (YoungDiagram.card_ofPartition p)
    simp [headLabels, starSq, starSqValue, contentSq, h0]
  | succ k ih =>
    have hsum : proj hk p = ∑ q : Nat.Partition k, proj (Nat.le_of_succ_le hk) q * proj hk p := by
      rw [← sum_mul, sum_proj, one_mul]
    rw [hsum, mul_sum, smul_sum]
    refine sum_congr rfl fun q _ => ?_
    have hkn : k < n := hk
    set v := proj hkn.le q * proj hk p
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨x, hx, hp⟩ := exists_added_box hkn q p hv
    have hj := jucysMurphy_mul_eq_smul hkn q p (v := v)
      (show proj hkn.le q * v = v by unfold v; rw [← mul_assoc, proj_self])
      (show proj hk p * v = v by
        unfold v
        rw [← mul_assoc, ← proj_comm hkn q p, mul_assoc, proj_self])
    have hprev : starSq (headLabels n k) * v = (starSqValue q : ℂ) • v := by
      unfold v
      rw [← mul_assoc, ih, smul_mul_assoc]
    rw [starSq_headLabels_succ hkn, sub_mul, add_mul, hprev, mul_assoc, sq, mul_assoc, hj,
      mul_smul_comm, hj, smul_smul, ← sq, smul_mul_assoc, one_mul,
      starSqValue_add_box q p hx hp, sub_smul, add_smul, mul_smul]
    simp only [show (3 : ℂ) = 1 + 1 + 1 by norm_num,
      show (3 : MonoidAlgebra ℂ (Perm (Fin n))) = 1 + 1 + 1 by norm_num,
      add_smul, add_mul, one_smul, one_mul]

theorem starSq_mul_idem (p : Nat.Partition n) :
    starSq univ * centralIdempotent p = (starSqValue p : ℂ) • centralIdempotent p := by
  have h := starSq_headLabels_mul_proj le_rfl p
  rwa [headLabels_self, proj, blockLeftAlg_refl] at h

theorem starTotal_univ :
    starTotal (univ : Finset (Fin n)) = (2 : ℂ) • transpositionSum n := by
  have h : swapSum n = (n : ℂ) • (1 : MonoidAlgebra ℂ (Perm (Fin n))) + starTotal univ := by
    rw [← show ∑ _i : Fin n, (1 : MonoidAlgebra ℂ (Perm (Fin n))) = (n : ℂ) • 1 by
      rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]]
    rw [starTotal, ← sum_add_distrib, swapSum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have he : edge i i = 1 := by rw [edge, swap_self, ← Perm.one_def]; rfl
    rw [← he, starSum_eq, add_sum_erase _ (fun j => edge j i) (mem_univ i)]
    rfl
  rw [swapSum_eq, add_comm] at h
  exact (add_left_cancel h).symm

theorem starTotal_mul_idem (p : Nat.Partition n) :
    starTotal univ * centralIdempotent p = (2 * (contentSum p : ℂ)) • centralIdempotent p := by
  rw [starTotal_univ, smul_mul_assoc, transpositionSum_mul_centralIdempotent, smul_smul]

end Lieb.Tableau
