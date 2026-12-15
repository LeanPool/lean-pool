/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Parity

/-! # Bounds obtained from the integral two-ended reserve -/

@[expose] public section

namespace BurnsideX.Proof

/-- An odd exponent at least 31 has the integral offset used by the
61-period reserve. -/
theorem exists_integral_comparison_offset {n : ℕ} (hn : Odd n) (hmin : 31 ≤ n) :
    ∃ k : ℕ, n = 2 * k + 31 := by
  obtain ⟨a, ha⟩ := hn
  have hmul : 2 * 15 ≤ 2 * a :=
    Nat.le_of_succ_le_succ (show 2 * 15 + 1 ≤ 2 * a + 1 from ha ▸ hmin)
  have h15 : 15 ≤ a := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos 1)
  refine ⟨a - 15, ha.trans ?_⟩
  calc
    2 * a + 1 = 2 * ((a - 15) + 15) + 1 :=
      congrArg (fun t : ℕ => 2 * t + 1) (Nat.sub_add_cancel h15).symm
    _ = 2 * (a - 15) + 31 := by rw [Nat.mul_add, Nat.add_assoc]

/-- The two integral costs exactly exhaust the complementary budget. -/
theorem integral_comparison_budget {n k : ℕ} (h : n = 2 * k + 31) :
    ((k : ℚ) + 61) + (k : ℚ) = (n : ℚ) + 30 := by
  have hsum : (31 : ℚ) + 30 = 61 :=
    (Nat.cast_add 31 30).symm.trans
      (congrArg (fun t : ℕ => (t : ℚ)) (show 31 + 30 = 61 from rfl))
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, two_mul,
    add_assoc ((k : ℚ) + k) 31 30, hsum]
  exact add_right_comm _ _ _

/-- At odd exponents the new short-side threshold is an integer. -/
theorem integral_comparison_threshold {n k : ℕ} (h : n = 2 * k + 31) :
    (k : ℚ) + 61 = (n : ℚ) / 2 + 91 / 2 := by
  have hsum : (31 : ℚ) + 91 = 122 :=
    (Nat.cast_add 31 91).symm.trans
      (congrArg (fun t : ℕ => (t : ℚ)) (show 31 + 91 = 122 from rfl))
  have hdouble : (61 : ℚ) * 2 = 122 :=
    (Nat.cast_mul 61 2).symm.trans
      (congrArg (fun t : ℕ => (t : ℚ)) (show 61 * 2 = 122 from rfl))
  rw [← add_div]
  apply Eq.symm
  apply (div_eq_iff (ne_of_gt (show (0 : ℚ) < 2 from zero_lt_two))).mpr
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_assoc, hsum,
    add_mul, hdouble, mul_comm (k : ℚ) 2]

/-- If both orientations reached the integral threshold, the reserve
would transport one of them to the other's corner and exceed its budget. -/
theorem exists_uniformly_short_side_of_integral_reserve {ι : Type*}
    (cost : Bool → ι → ℚ) (n : ℚ) (k : ℕ)
    (hbudget : ∀ i, cost false i + cost true i < n + 30)
    (hreserve : ∀ own i j, (k : ℚ) + 61 ≤ cost own i → (k : ℚ) < cost own j)
    (hsum : n + 30 ≤ ((k : ℚ) + 61) + (k : ℚ)) :
    ∃ own : Bool, ∀ i, cost own i < (k : ℚ) + 61 := by
  classical
  by_cases hshort : ∀ i, cost false i < (k : ℚ) + 61
  · exact ⟨false, hshort⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hshort
    refine ⟨true, fun j => ?_⟩
    apply lt_of_not_ge
    intro hj
    have hother : (k : ℚ) < cost true i := hreserve true j i hj
    have hlarge : n + 30 < cost false i + cost true i :=
      hsum.trans_lt (add_lt_add_of_le_of_lt (le_of_not_gt hi) hother)
    exact (lt_irrefl (n + 30)) (hlarge.trans (hbudget i))

/-- Only the actual winning minimum and an admissible opposite candidate
are needed for the integral winning-side bound. -/
theorem winner_measure_lt_of_integral_reserve (n value minimum opposite oppositeMinimum : ℚ)
    (k : ℕ) (hsum : n + 30 ≤ ((k : ℚ) + 61) + (k : ℚ))
    (hbudget : value + opposite < n + 30)
    (hreserve : (k : ℚ) + 61 ≤ value → (k : ℚ) < minimum)
    (hopposite : oppositeMinimum ≤ opposite) (hwinner : minimum ≤ oppositeMinimum) :
    value < (k : ℚ) + 61 := by
  apply lt_of_not_ge
  intro hlarge
  have hother : (k : ℚ) < opposite := (hreserve hlarge).trans_le (hwinner.trans hopposite)
  have htotal := hsum.trans_lt (add_lt_add_of_le_of_lt hlarge hother)
  exact (lt_irrefl (n + 30)) (htotal.trans hbudget)

/-- A winning minimum cannot have a high column that the opposite
orientation is allowed to use. Only the two actual minima occur here. -/
theorem no_admissible_high_column_of_integral_reserve
    (cost : Bool → Bool → Bool → ℚ) (n : ℚ) (k : ℕ)
    (hsum : n + 30 ≤ ((k : ℚ) + 61) + (k : ℚ))
    (hbudget : ∀ l q, cost l false q + cost l true q < n + 30)
    (hreserve : ∀ own l q l' q', (k : ℚ) + 61 ≤ cost l own q →
      (k : ℚ) < cost l' own q')
    (allowedLeft allowedRight : Bool → Prop) (minimum : Bool → Bool × Bool)
    (hminimumAllowed : ∀ side, allowedLeft (minimum side).1 ∧
      allowedRight (minimum side).2)
    (hminimum : ∀ side l q, allowedLeft l → allowedRight q →
      cost (minimum side).1 side (minimum side).2 ≤ cost l side q)
    (own : Bool)
    (hwinner : cost (minimum own).1 own (minimum own).2 ≤
      cost (minimum (!own)).1 (!own) (minimum (!own)).2)
    (q : Bool) (hAllowed : allowedRight q)
    (hHigh : ∀ l, (k : ℚ) + 61 < cost l own q) : False := by
  have hOwn : (k : ℚ) < cost (minimum own).1 own (minimum own).2 :=
    hreserve own (minimum own).1 q (minimum own).1 (minimum own).2
      (hHigh (minimum own).1).le
  have hPair : cost (minimum (!own)).1 own q +
      cost (minimum (!own)).1 (!own) q < n + 30 := by
    cases own with
    | false => exact hbudget (minimum true).1 q
    | true => exact (add_comm _ _).trans_lt (hbudget (minimum false).1 q)
  have hOpposite : cost (minimum (!own)).1 (!own) q < (k : ℚ) := by
    apply lt_of_add_lt_add_left (a := (k : ℚ) + 61)
    exact ((add_le_add (hHigh (minimum (!own)).1).le le_rfl).trans_lt hPair).trans_le hsum
  have hMinimumOpposite := hminimum (!own) (minimum (!own)).1 q
    (hminimumAllowed (!own)).1 hAllowed
  exact (lt_irrefl (k : ℚ)) ((hOwn.trans_le hwinner).trans (hMinimumOpposite.trans_lt hOpposite))

/-- The natural half gives a uniform transport level. At odd exponents
its cap is one half below the older rational-half cap. -/
theorem exists_natural_half_comparison_offset {n : ℕ} (hn : 30 ≤ n) :
    ∃ k : ℕ, (n : ℚ) + 30 ≤ ((k : ℚ) + 61) + (k : ℚ) ∧
      (k : ℚ) + 61 = ((n / 2 : ℕ) : ℚ) + 46 := by
  let h := n / 2
  let k := h - 15
  have hh : 15 ≤ h := (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr hn
  have hk : k + 15 = h := Nat.sub_add_cancel hh
  have h31 : 2 * k + 31 = 2 * h + 1 := by
    rw [← hk, Nat.mul_add, Nat.add_assoc]
  have hmod : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 1))
  have hn' : n ≤ 2 * k + 31 := by
    rw [h31]
    calc
      n = n % 2 + 2 * h := (Nat.mod_add_div n 2).symm
      _ ≤ 1 + 2 * h := Nat.add_le_add_right hmod _
      _ = _ := Nat.add_comm _ _
  refine ⟨k, ?_, ?_⟩
  · have h61 : (31 : ℚ) + 30 = 61 := (Nat.cast_add 31 30).symm
    calc
      (n : ℚ) + 30 ≤ ((2 * k + 31 : ℕ) : ℚ) + 30 :=
        add_le_add (Nat.cast_le.mpr hn') le_rfl
      _ = ((k : ℚ) + 61) + (k : ℚ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
          two_mul, add_assoc, h61, add_right_comm]
  · change (k : ℚ) + ((61 : ℕ) : ℚ) = (h : ℚ) + ((46 : ℕ) : ℚ)
    rw [← Nat.cast_add k 61, ← Nat.cast_add h 46]
    exact congrArg (fun b : ℕ => (b : ℚ))
      ((Nat.add_assoc k 15 46).symm.trans (congrArg (fun b => b + 46) hk))

/-- Monotonicity back to the rational half permits existing wider
interfaces to consume the sharpened actual-winner estimate. -/
theorem natural_half_le_rational_half (n : ℕ) : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
  apply (le_div_iff₀ zero_lt_two).mpr
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ)).mpr (Nat.div_mul_le_self n 2)

/-- A natural-half budget retains the extra unit available at odd
exponents; no parity hypothesis is needed by its consumers. -/
theorem nat_div_two_add_le_of_twice_le_succ {n a : ℕ} (h : 2 * a ≤ n + 1) :
    n / 2 + a ≤ n := by
  apply Nat.le_of_not_gt
  intro hlarge
  have hdouble : 2 * (n + 1) ≤ 2 * (n / 2 + a) :=
    Nat.mul_le_mul_left 2 hlarge
  have hhalf : 2 * (n / 2) ≤ n :=
    (Nat.mul_comm 2 (n / 2)).trans_le (Nat.div_mul_le_self n 2)
  have hcap : 2 * (n / 2 + a) ≤ n + (n + 1) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add hhalf h
  have hjoined := hdouble.trans hcap
  have hleft : 2 * (n + 1) = (n + n) + 2 := by
    rw [Nat.mul_add, Nat.two_mul n, Nat.mul_one]
  have hright : n + (n + 1) = (n + n) + 1 := (Nat.add_assoc n n 1).symm
  rw [hleft, hright] at hjoined
  exact Nat.not_succ_le_self 1 (Nat.le_of_add_le_add_left hjoined)

/-- The older rational-half endpoint pays for a high turn and its
two-ended reserve once the exponent is at least 492. -/
theorem rational_half_directed_endpoint_budget {n : ℕ} (hn : 492 ≤ n) :
    (139 : ℚ) + ((n : ℚ) / 2 + 46) + 61 ≤ n := by
  have hhalf : (246 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    have hdouble : (246 : ℚ) * 2 = 492 := (Nat.cast_mul 246 2).symm
    exact hdouble.trans_le ((Nat.cast_le (α := ℚ)).mpr hn)
  have hsum : (139 : ℚ) + 46 + 61 = 246 := by
    rw [show (139 : ℚ) + 46 = 185 from (Nat.cast_add 139 46).symm]
    exact (Nat.cast_add 185 61).symm
  rw [← add_assoc 139 ((n : ℚ) / 2) 46, add_comm 139 ((n : ℚ) / 2),
    add_assoc ((n : ℚ) / 2) 139 46, add_assoc ((n : ℚ) / 2) (139 + 46) 61, hsum]
  exact (add_le_add (le_refl ((n : ℚ) / 2)) hhalf).trans_eq (add_halves _)

/-- The actual natural-half endpoint pays for the same high turn and
reserve already at 491. This numerical implication does not need oddness. -/
theorem natural_half_directed_endpoint_budget {n : ℕ} (hn : 491 ≤ n) :
    (139 : ℚ) + (((n / 2 : ℕ) : ℚ) + 46) + 61 ≤ n := by
  have hhalf : n / 2 + 246 ≤ n :=
    nat_div_two_add_le_of_twice_le_succ (Nat.succ_le_succ hn)
  have hsum : (139 : ℚ) + 46 + 61 = 246 := by
    rw [show (139 : ℚ) + 46 = 185 from (Nat.cast_add 139 46).symm]
    exact (Nat.cast_add 185 61).symm
  rw [← add_assoc 139 ((n / 2 : ℕ) : ℚ) 46, add_comm 139 ((n / 2 : ℕ) : ℚ),
    add_assoc ((n / 2 : ℕ) : ℚ) 139 46,
    add_assoc ((n / 2 : ℕ) : ℚ) (139 + 46) 61, hsum]
  have hcast := (Nat.cast_le (α := ℚ)).mpr hhalf
  rw [Nat.cast_add, Nat.cast_ofNat] at hcast
  exact hcast

end BurnsideX.Proof
