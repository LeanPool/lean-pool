/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.RateNat

/-!
# Integer propagation of the moment estimate

The previous moment, the short sum and the final minimum are stored in units
of `1 / s`. The growth rate and the cutoff comparison use exact fractions.
-/

public section

namespace Lieb.Tableau

open Finset

variable {n k lo hi s : ℕ}

/-- Natural-number division rounded up for positive denominators. -/
@[expose] def ceilQuot (a b : ℕ) : ℕ := (a + (b - 1)) / b

theorem div_le_ceilQuot (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ceilQuot a b := by
  have h := Nat.lt_div_mul_add (a := a + (b - 1)) hb
  rw [div_le_iff₀ (Nat.cast_pos.2 hb)]
  unfold ceilQuot
  exact_mod_cast (show a ≤ (a + (b - 1)) / b * b by omega)

/-- Accumulate the first `j` terms of the weighted short sum. -/
@[expose] def shortNat (s H : ℕ) (E : ℕ → ℕ × ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => shortNat s H E k j +
      ceilQuot (s * (H + 1 - j) * (k + 1).descFactorial j * (E j).1) (E j).2

theorem shortSum_le_shortNat (s H : ℕ) (E : ℕ → ℕ × ℕ) (k : ℕ)
    (hE : ∀ j ≤ H, 0 < (E j).2) :
    s * shortSum H (ratio ∘ E) k ≤ shortNat s H E k (H + 1) := by
  have h : ∀ m ≤ H + 1, (s : ℝ) * (∑ j ∈ range m, (H + 1 - j : ℝ) *
      ((Nat.descFactorial (k + 1) j : ℝ) * ratio (E j))) ≤ shortNat s H E k m := by
    intro m hm
    induction m with
    | zero => simp [shortNat]
    | succ j ih =>
      rw [sum_range_succ, mul_add, shortNat, Nat.cast_add]
      refine add_le_add (ih (by omega)) ?_
      apply le_trans _ (div_le_ceilQuot _ _ (hE j (by omega)))
      rw [ratio]
      push_cast [Nat.cast_sub (show j ≤ H + 1 by omega)]
      exact le_of_eq (by ring)
  exact h _ le_rfl

/-- One integer step. If the mean-support cutoff is inactive, only the growth
estimate is used. -/
@[expose] def stepNat (s H : ℕ) (E : ℕ → ℕ × ℕ) (k : ℕ) (r : ℕ × ℕ) (v : ℕ) : ℕ :=
  let d := r.1 + r.2
  let base := ceilQuot (d * v) r.2
  let cut := (H + 1) * d - (k + 1) * r.1
  if 0 < cut then min base (ceilQuot (shortNat s H E k (H + 1) * d) cut) else base

theorem stepNat_sound (p : Nat.Partition n) (hk : k < n) (s H : ℕ) (E : ℕ → ℕ × ℕ)
    (hE : ∀ j ≤ H, 0 < (E j).2) (he : ∀ j ≤ H, mass p j ≤ ratio (E j))
    (r : ℕ × ℕ) (hr : 0 < r.2) (v : ℕ) (hv : s * moment p hk.le ≤ v)
    (hg : moment p hk ≤ (1 + ratio r) * moment p hk.le) :
    s * moment p hk ≤ stepNat s H E k r v := by
  have hpos : (0 : ℝ) < r.2 := Nat.cast_pos.2 hr
  have hd : (0 : ℝ) < r.1 + (r.2 : ℝ) := by positivity
  have hr' : 0 ≤ ratio r := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hbase : s * moment p hk ≤ ceilQuot ((r.1 + r.2) * v) r.2 := by
    refine (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg s)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hv (add_nonneg zero_le_one hr')).trans ?_
    refine le_trans ?_ (div_le_ceilQuot _ _ hr)
    rw [ratio, Nat.cast_mul, Nat.cast_add]
    exact le_of_eq (by field_simp; ring)
  unfold stepNat
  dsimp only
  split
  · rename_i hcut
    rw [Nat.cast_min]
    refine le_min hbase ?_
    have hlt : (k + 1) * (r.1 : ℝ) < (H + 1) * (r.1 + (r.2 : ℝ)) := by
      exact_mod_cast tsub_pos_iff_lt.mp hcut
    have hmean : meanCap k (ratio r) = (k+1 : ℝ) * r.1 / (r.1 + (r.2 : ℝ)) := by
      rw [meanCap, ratio, show 1 + (r.1 : ℝ) / r.2 = (r.1 + (r.2 : ℝ)) / r.2 by field_simp; ring]
      field_simp
    have hm : meanCap k (ratio r) < H + 1 := by rw [hmean]; exact (div_lt_iff₀ hd).2 hlt
    have hu := moment_le_of_mean p hk H hr' hg hm (ratio ∘ E) he
    change moment p hk ≤ shortSum H (ratio ∘ E) k / ((H + 1 : ℝ) - meanCap k (ratio r)) at hu
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)).trans ?_
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (shortSum_le_shortNat s H E k hE)
      (sub_nonneg.2 hm.le)).trans ?_
    refine le_trans ?_ (div_le_ceilQuot _ _ hcut)
    rw [hmean, Nat.cast_mul, Nat.cast_sub (tsub_pos_iff_lt.mp hcut).le]
    push_cast
    rw [show (H + 1 : ℝ) - (k+1) * r.1 / (r.1 + (r.2 : ℝ)) =
      ((H + 1) * (r.1 + (r.2 : ℝ)) - (k+1) * r.1) / (r.1 + (r.2 : ℝ)) by field_simp,
      div_div_eq_mul_div]
  · exact hbase

/-- Integer upper bounds for all the moments. -/
@[expose] def momentNat (lo hi H s A U G : ℕ) (E : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => stepNat s H E k (rateNat lo hi s A U G k) (momentNat lo hi H s A U G E k)

theorem moment_le_nat (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hk : k ≤ lo)
    (hs : 0 < s) (A U G H : ℕ)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells,
      ((x.2 : ℝ) - x.1) ^ 2 ≤ A / (s : ℝ) * n)
    (hU : contentSq p ≤ U / (s : ℝ) * (n : ℝ) ^ 2)
    (hG : G / (s : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (E : ℕ → ℕ × ℕ) (hE : ∀ j ≤ H, 0 < (E j).2) (he : ∀ j ≤ H, mass p j ≤ ratio (E j)) :
    s * moment p (hk.trans hlo) ≤ momentNat lo hi H s A U G E k := by
  induction k with
  | zero => simp [momentNat]
  | succ k ih =>
    rw [momentNat]
    refine stepNat_sound p (hk.trans hlo) s H E hE he _ (rateNat_pos (hlo.trans hhi) hk hs A U G)
      _ (ih (Nat.le_of_succ_le hk)) ?_
    refine (moment_succ_le_interval p hlo hhi hk (by positivity) hcap hU hG).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (intervalRate_le_rateNat (hlo.trans hhi) hk hs A U G)) (moment_nonneg _ _)

end Lieb.Tableau
