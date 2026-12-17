/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Grouped

/-! # Short coefficients from the signed character machine -/

public section

namespace Lieb.Tableau
namespace Machine

open Finset LiebAll.Cycles LiebAll.Cycles.Bands

variable {n l k m b : ℕ} {p : Nat.Partition n} {v : Table}

/-- The support-`l` charge for the short coefficient with `k` cycles. -/
@[expose] def coeff (m b : ℕ) (v : Table) (k l : ℕ) : ℕ :=
  let j := b/2
  ceilQuot (j.descFactorial k * k.factorial * 15^(l-2*k) * total m v 1 k l)
    (j^k * 4^(l-2*k))

theorem coeff_sound (hv : Sound p (invRoot n) 20 20 v)
    (hm : 20 ≤ m) (hmn : m ≤ n) (hnb : n ≤ b) (hl : l ≤ 20) (hk : k ≤ 10) :
    units * charCoeff p ((hl.trans hm).trans hmn) k (15/4) (matchCap n k) ≤ coeff m b v k l := by
  have hj : 0 < b/2 := by omega
  have hcap := matchCap_mono (show 2 ≤ n by omega) hnb (show k ≤ n/2 by omega)
  have hw := mass_le_total hv (by omega : 0 < m) hmn hl (hl.trans hm) k
  let w := LiebAll.Cycles.mass l k (charNorm p ((hl.trans hm).trans hmn))
  have hw0 : 0 ≤ w := LiebAll.Cycles.mass_nonneg ..
  calc
    _ = matchCap n k * k.factorial * (15/4:ℝ)^(l-2*k) * (units * w) := by
      unfold charCoeff w
      ring
    _ ≤ matchCap b k * k.factorial * (15/4:ℝ)^(l-2*k) * total m v 1 k l := by
      have := matchCap_nonneg b k
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcap (by positivity)) (by positivity)) hw (by positivity)
        (by positivity)
    _ ≤ _ := by
      refine le_trans ?_ (div_le_ceilQuot _ _ (by positivity))
      simp only [matchCap, div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_eq (by ring)

/-- The coefficient allowance obtained by summing support sizes through 20. -/
@[expose] def short (m b : ℕ) (v : Table) (k : ℕ) : ℕ :=
  ((List.range 21).map (coeff m b v k)).sum

theorem short_sound (hv : Sound p (invRoot n) 20 20 v)
    (hm : 20 ≤ m) (hmn : m ≤ n) (hnb : n ≤ b) (hk : k ≤ 10) :
    units * shortCoeff p (matchCap n k) k ≤ short m b v k := by
  rw [shortCoeff, mul_sum, short, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (s := (Icc 2 n).filter (fun i => i ≤ 20)) (fun i hi => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp hi).2)) (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro i hi
  obtain ⟨he, hl⟩ := mem_filter.mp hi
  rw [dite_eq_left (mem_Icc.mp he).2]
  exact coeff_sound hv hm hmn hnb hl hk

/-- Test the scaled energy against a decimal target. -/
@[expose] def energyTest (z : Cell) (v : Table) (l : ℕ) : Bool :=
  let e := z.initial l
  decide (total z.lo v 2 0 l * e.2 ≤ units * e.1)

/-- Test the scaled short coefficient against the designated band. -/
@[expose] def shortTest (z : Cell) (t : Targets) (v : Table) (k : ℕ) : Bool :=
  decide (short z.lo z.hi v k ≤ t.head k)

/-- Checks the support-energy and short-coefficient allowances for a tableau table. -/
@[expose] def check (z : Cell) (t : Targets) (v : Table) : Bool :=
  (List.range 21).all (energyTest z v) &&
    (List.range 10).all (fun j => shortTest z t v (j+1))

theorem check_sound {z : Cell} {t : Targets}
    (hv : Sound p (invRoot n) 20 20 v) (hm : 20 ≤ z.lo) (hmn : z.lo ≤ n) (hnb : n ≤ z.hi)
    (hc : check z t v = true) :
    (∀ l ≤ 20, Tableau.mass p l ≤ ratio (z.initial l)) ∧
    (∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤ t.head k) := by
  obtain ⟨he, hs⟩ := Bool.and_eq_true_iff.mp hc
  constructor
  · intro l hl
    have h := of_decide_eq_true (List.all_eq_true.mp he l (List.mem_range.mpr (by omega)))
    have hu := energy_le_total hv (by omega : 0 < z.lo) hmn hl (hl.trans hm)
    rw [ratio, le_div_iff₀ (Nat.cast_pos.mpr (z.initial_pos l))]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr units_pos)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans (by exact_mod_cast h)
  · rintro (_|k) h hk
    · omega
    have hn := of_decide_eq_true (List.all_eq_true.mp hs k (List.mem_range.mpr (by omega)))
    exact (short_sound hv hm hmn hnb hk).trans (Nat.cast_le.mpr hn)

end Machine

end Lieb.Tableau
