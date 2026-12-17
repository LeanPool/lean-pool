/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Corners

/-!
# Widths controlled by the binomial test

These two intermediate lemmas from HeightDropSeven are private there.
-/
public section
namespace LiebAll.Rank
open Lieb Lieb.SWD Finset
open scoped ComplexOrder

private theorem prod_rhoB_self_le_one_of_nat {r q K : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hK : K ≤ q)
    (hle : ∏ j ∈ range K, ((r + j) * (2 * q - 2 - j)) ≤
      ∏ j ∈ range K, ((r + 3 * q - 2 - j) * (q - j))) :
    ∏ j ∈ range K, rhoB r q q j ≤ 1 := by
  have hden_pos : (0 : ℝ) < ∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ) := by
    refine Finset.prod_pos fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h1 : 0 < r + 3 * q - 2 - j := by omega
    have h2 : 0 < q - j := by omega
    exact_mod_cast Nat.mul_pos h1 h2
  have hmul : (∏ j ∈ range K, rhoB r q q j) *
      (∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ)) =
      ∏ j ∈ range K, (((r + j) * (2 * q - 2 - j) : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    unfold rhoB
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    have h1 : (r : ℝ) + 2 * q + q - 2 - j ≠ 0 := by
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast (show j + 1 ≤ q by omega)
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have h2 : (q : ℝ) - j ≠ 0 := by
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast (show j + 1 ≤ q by omega)
      linarith
    have h3 : (r : ℝ) + 3 * q - 2 - j = (r : ℝ) + 2 * q + q - 2 - j := by ring
    have h4 : (2 : ℝ) * q - 2 - j = (q : ℝ) + q - 2 - j := by ring
    rw [h3, h4]
    field_simp
  have hleR : (∏ j ∈ range K, (((r + j) * (2 * q - 2 - j) : ℕ) : ℝ)) ≤
      ∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ) := by
    exact_mod_cast hle
  exact le_of_mul_le_mul_right (by linarith) hden_pos

private theorem binomial_test_of_prod_rhoB_self_le_one {r q b K0 : ℕ}
    (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q) (hK0q : K0 ≤ q)
    (hKK0 : 2 * (b / 2) ≤ K0) (hprod : ∏ j ∈ range K0, rhoB r q q j ≤ 1) :
    2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)) := by
  set K := 2 * (b / 2)
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · exact Or.inl h0
  right
  have hKb : K ≤ b := by omega
  have hlink := prod_rhoB_mul hr hq hb K hKb
  have hle1 : ∏ j ∈ range K, rhoB r q b j ≤ 1 := by
    have hstep : ∏ j ∈ range K, rhoB r q b j ≤ ∏ j ∈ range K, rhoB r q q j :=
      Finset.prod_le_prod₀ (fun j hj => (rhoB_pos hr hq hb (by
        have := Finset.mem_range.1 hj; omega)).le)
        (fun j hj => rhoB_le_rhoB_self hr hq hb (by have := Finset.mem_range.1 hj; omega))
    refine hstep.trans ?_
    have hposq : ∀ j, j < q → 0 < rhoB r q q j := fun j hj => rhoB_pos hr hq le_rfl hj
    by_cases hlast : rhoB r q q (K - 1) ≤ 1
    · refine Finset.prod_le_one₀ (fun j hj => (hposq j (by
        have := Finset.mem_range.1 hj; omega)).le) (fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      exact (rhoB_self_mono hr hq (by omega : j ≤ K - 1) (by omega)).trans hlast
    · replace hlast := not_le.1 hlast
      rw [← Finset.prod_range_mul_prod_Ico _ hKK0] at hprod
      have hIco : 1 ≤ ∏ j ∈ Finset.Ico K K0, rhoB r q q j := by
        have h := Finset.prod_le_prod₀ (s := Finset.Ico K K0) (f := fun _ => (1 : ℝ))
          (g := fun j => rhoB r q q j) (fun _ _ => zero_le_one) (fun j hj => by
            have hj := Finset.mem_Ico.1 hj
            exact (hlast.trans_le (rhoB_self_mono hr hq (by omega) (by omega))).le)
        simpa using h
      have hP0 : 0 ≤ ∏ j ∈ range K, rhoB r q q j := Finset.prod_nonneg fun j hj =>
        (hposq j (by have := Finset.mem_range.1 hj; omega)).le
      nlinarith
  have hC : (0 : ℝ) ≤ ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    positivity
  have hfin : (((r + K - 1).choose K : ℕ) : ℝ) * (((q + b - 2).choose K : ℕ) : ℝ) ≤
      ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    rw [← hlink]
    exact mul_le_of_le_one_left hC hle1
  exact_mod_cast hfin


/-- Checks the factorial product comparison used to screen a width. -/
@[expose] def widthCheck (r q : ℕ) : Bool :=
  let k := 2 * (q / 2)
  decide (block (fun j => (r+j)*(2*q-2-j)) k ≤ block (fun j => (r+3*q-2-j)*(q-j)) k)

theorem width_drop {n r : ℕ} (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 = r + 1) (hr : 1 ≤ r)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition p).rowLen 0)
    (ht : 1019 * r ≤ 250 * (YoungDiagram.ofPartition p).rowLen 0 ∨
      widthCheck r ((YoungDiagram.ofPartition p).rowLen 0) = true) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  apply Lieb.firstRow_height_drop_of_binomial_test n r p hh hr hq
  set q := (YoungDiagram.ofPartition p).rowLen 0
  have hb := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)
  rcases ht with h | h
  · exact (Lieb.binomial_test_of_sharp_width _ _ _ hr hb h).2
  have hk : 2*(q/2) ≤ q := by omega
  apply binomial_test_of_prod_rhoB_self_le_one hr (by omega) hb hk (by omega)
  apply prod_rhoB_self_le_one_of_nat hr (by omega) hk
  unfold widthCheck at h
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h)
  rw [block_prod, block_prod] at h'
  exact_mod_cast h'

/-- Checks the screened widths for a given height cap after removing the listed exceptions. -/
@[expose] def ordinaryWidths (r : ℕ) (exc : List ℕ) : Bool :=
  (List.range 42).all fun q => decide (q ≤ r) || exc.contains q || widthCheck r q

theorem width_of_check {r q : ℕ} {exc : List ℕ}
    (hr : r ≤ 10) (hq : r < q) (ht : ordinaryWidths r exc = true) (hn : q ∉ exc) :
    1019*r ≤ 250*q ∨ widthCheck r q = true := by
  by_cases h : q < 42
  · have hh := List.all_eq_true.mp ht q (List.mem_range.mpr h)
    exact Or.inr (by simpa [hn, not_le.mpr hq] using hh)
  exact Or.inl (by omega)

theorem ordinary_7 : ordinaryWidths 7 [8,10,12,14] = true := by decide +kernel
theorem ordinary_8 : ordinaryWidths 8 [10,12,14,16,18] = true := by decide +kernel
theorem ordinary_9 : ordinaryWidths 9 [10,12,14,16,18,20,22] = true := by decide +kernel
theorem ordinary_10 : ordinaryWidths 10 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] =
    true :=
  by decide +kernel

end LiebAll.Rank
