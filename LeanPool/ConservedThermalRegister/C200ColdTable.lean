/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GaussianTail

/-! # Explicit dyadic Gaussian probability table on the original signed native law
One finite integer table is rounded down against an upper bound for the full partition;
only afterwards is the residual put at zero. The unrounded common mass is not replaced
by mass that was manufactured by the zero-site fill. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset C200.Entropy.Pulse
/-- Dense cutoff coordinates: the origin and one signed pair per positive magnitude. -/
abbrev Sites (m : ℕ) :=
  Option (Fin m × Bool)
/-- The actual signed lattice coordinate for a table entry. -/
def site {m : ℕ} : Sites m → ℤ
  | none => 0
  | some (i, true) => (i.val : ℤ) + 1
  | some (i, false) => -((i.val : ℤ) + 1)
theorem site_injective (m : ℕ) : Function.Injective (@site m) := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => simp
    | some b => obtain ⟨i, b⟩ := b; cases b <;> simp [site] <;> omega
  | some a =>
    obtain ⟨i, a⟩ := a
    cases b with
    | none => cases a <;> simp [site] <;> omega
    | some b => obtain ⟨j, b⟩ := b; cases a <;> cases b <;> simp [site] <;> omega
theorem site_sum (f : ℤ → ℝ) (m : ℕ) : ∑ i : Sites m, f (site i) = within f m :=
  by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, site]
  exact congrArg (f 0 + ·) (Fin.sum_univ_eq_sum_range (shell f) m)
/-- Bounded rational partition upper bound from all computed upper endpoints and both tails.
-/
def partitionUp (m : ℕ) (cell : Sites m → ℚ × ℚ) : ℚ :=
  2 * (1 / 2 : ℚ) ^ m + ∑ i, (cell i).2
/-- Verified common mass as a numerator on grid size N. -/
def digits {m : ℕ} (cell : Sites m → ℚ × ℚ) (N : ℕ) (i : Sites m) : ℕ :=
  ⌊(N : ℚ) * (max 0 (cell i).1 / partitionUp m cell)⌋₊
/-- Reinsert only the unmatched residual at the zero site, yielding a true PMF. -/
def filled {m : ℕ} (cell : Sites m → ℚ × ℚ) (N : ℕ) (i : Sites m) : ℕ :=
  digits cell N i + if i = none then N - ∑ t, digits cell N t else 0
/-- A certified outer enclosure for the literal two-sided infinite-temperature partition
at positive T; each finite endpoint was evaluated with outward rounding. -/
theorem partition_covers {u T : ℝ} (tp : 0 < T) (m : ℕ) (hu : 2 * |u| ≤ m) (ht : 8 * T ≤ m)
    (cell : Sites m → ℚ × ℚ) (hi : ∀ i, gWeight (1 / (2 * T)) u (site i) ≤ ((cell i).2 : ℝ)) :
    (∑' z : ℤ, gWeight (1 / (2 * T)) u z) ≤ (partitionUp m cell : ℝ) :=
  by
  have b := true_partition_upper tp m hu ht
  rw [← site_sum] at b
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  dsimp [partitionUp]; push_cast
  linarith
/-- Each low digit, interpreted before the residual is added, is dominated by the
correct full one-site probability, not a probability normalized at the cutoff. -/
theorem digit_below {u T : ℝ} (tp : 0 < T) (m : ℕ) (hu : 2 * |u| ≤ m) (ht : 8 * T ≤ m)
    (cell : Sites m → ℚ × ℚ) (lo : ∀ i, ((cell i).1 : ℝ) ≤ gWeight (1 / (2 * T)) u (site i))
    (hi : ∀ i, gWeight (1 / (2 * T)) u (site i) ≤ ((cell i).2 : ℝ)) (N : ℕ) (hN : 0 < N)
    (i : Sites m) : ((digits cell N i : ℕ) : ℝ) / N ≤ gLaw (1 / (2 * T)) u (site i) :=
  by
  let Z := ∑' z : ℤ, gWeight (1 / (2 * T)) u z
  have Zp : 0 < Z := gaussian_partition_pos (by positivity) _
  have Zu := partition_covers tp m hu ht cell hi
  have up : (0 : ℚ) < partitionUp m cell := by exact_mod_cast Zp.trans_le Zu
  have f :=
    Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg N) (div_nonneg (le_max_left _ _) up.le) :
        (0 : ℚ) ≤ (N : ℚ) * (max 0 (cell i).1 / partitionUp m cell))
  have bound :
    ((digits cell N i : ℕ) : ℝ) ≤
      (N : ℝ) * (max 0 ((cell i).1 : ℝ) / (partitionUp m cell : ℝ)) :=
    by exact_mod_cast f
  refine (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr ?_
  rw [mul_comm]
  apply bound.trans; gcongr
  apply div_le_div₀ _ _ Zp Zu
  · exact (Real.exp_pos _).le
  · exact max_le (Real.exp_pos _).le (lo i)
private theorem digits_mem {m N : ℕ} (cell : Sites m → ℚ × ℚ) (up : 0 < partitionUp m cell)
    (low : ∀ i, max 0 (cell i).1 ≤ (cell i).2) (i : Sites m) :
    (digits cell N i : ℚ) ≤ N * ((cell i).2 / partitionUp m cell) :=
  by
  have h :=
    Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg N) (div_nonneg (le_max_left _ _) up.le) :
        (0 : ℚ) ≤ (N : ℚ) * (max 0 (cell i).1 / partitionUp m cell))
  exact
    h.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (low i) up.le)
        (Nat.cast_nonneg N))
theorem digits_sum_le {m N : ℕ} (cell : Sites m → ℚ × ℚ) (up : 0 < partitionUp m cell)
    (low : ∀ i, max 0 (cell i).1 ≤ (cell i).2) : ∑ i, digits cell N i ≤ N :=
  by
  have h := sum_le_sum (s := univ) (fun i _ => digits_mem (N := N) cell up low i)
  rw [← mul_sum, ← sum_div] at h
  have b : (∑ i, (cell i).2) ≤ partitionUp m cell := by
    dsimp [partitionUp]
    linarith [show (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ m by positivity]
  have rat := h.trans (mul_le_mul_of_nonneg_left ((div_le_one up).mpr b) (Nat.cast_nonneg N))
  simpa only [mul_one, ← Nat.cast_sum, Nat.cast_le] using rat
theorem filled_mass {m N : ℕ} (cell : Sites m → ℚ × ℚ) (up : 0 < partitionUp m cell)
    (low : ∀ i, max 0 (cell i).1 ≤ (cell i).2) : ∑ i, filled cell N i = N :=
  by
  have h := digits_sum_le (N := N) cell up low
  simp only [filled, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  omega
/-- An explicit missing-mass bound: normalization loss is the sum of both tails and
all endpoint widths divided by the native partition upper bound, plus one rounding unit
at each retained lattice site. -/
theorem exact_deficit_bound {m N : ℕ} (cell : Sites m → ℚ × ℚ) (up : 0 < partitionUp m cell)
    (hN : 0 < N) :
    1 - (∑ i, digits cell N i : ℕ) / ((N : ℕ) : ℚ) ≤
      (2 * (1 / 2 : ℚ) ^ m + ∑ i, ((cell i).2 - (cell i).1)) / partitionUp m cell +
        (2 * m + 1 : ℕ) / (N : ℚ) :=
  by
  let U := partitionUp m cell
  have nn : (0 : ℚ) < N := by exact_mod_cast hN
  have each (i : Sites m) : (N : ℚ) * ((cell i).1 / U) ≤ (digits cell N i : ℚ) + 1 := by
    exact
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right _ _) up.le)
            nn.le).trans
        ((Nat.lt_floor_add_one _).le)
  have h := sum_le_sum (s := univ) (fun i _ => each i)
  rw [← mul_sum, ← sum_div, sum_add_distrib] at h
  simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at h
  rw [sum_sub_distrib]
  have tot :
    (2 * (1 / 2 : ℚ) ^ m + ((∑ i, (cell i).2) - (∑ i, (cell i).1))) / U =
      1 - (∑ i, (cell i).1) / U :=
    by
    have rep :
      2 * (1 / 2 : ℚ) ^ m + ((∑ i, (cell i).2) - (∑ i, (cell i).1)) = U - (∑ i, (cell i).1) :=
      by dsimp [U, partitionUp]; ring
    rw [rep, sub_div, div_self up.ne']
  rw [tot]
  push_cast at h ⊢
  apply (le_of_mul_le_mul_right _ nn)
  simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ nn.ne']
  linarith only [h]
end C200.Coding.Resource
