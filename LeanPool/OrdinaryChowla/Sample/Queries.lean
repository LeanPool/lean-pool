/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Caps
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Query sites for a fixed rational exterior list

Distinct queries of one divisor are distinct integer sites. A collision
between two divisors identifies their ratio, with only k² possible ratios.
-/

@[expose] public section
open Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

/-- Integer offset obtained by scaling a rational shift by `d` and rounding down. -/
def offset (d : ℕ) (s : ℚ) : ℤ := ⌊(d : ℚ) * s⌋

/-- Scaling by `d` makes every rational shift in `J` integral. -/
def Clears (J : Finset ℚ) (d : ℕ) : Prop :=
  ∀ s ∈ J, (offset d s : ℚ) = d * s

/-- Integer positions to query at offset `i` and divisor `d`. -/
def queries (J : Finset ℚ) (i d : ℕ) : Finset ℤ :=
  J.image (fun s => (i : ℤ) + offset d s)

/-- Potential query positions from `-H` up to but excluding `2 * H`. -/
def sites (H : ℕ) : Finset ℤ :=
  (range (3 * H)).image (fun j : ℕ => (j : ℤ) - H)

/-- Sites with at least the required count of reduced divisors. -/
def eligible (A : Finset ℕ) (D H : ℕ) (U : ℝ) (n : ℕ) : Finset ℤ :=
  (sites H).filter fun j => U ≤ wPlus A D ((n : ℤ) + j)

/-- Members of the sampling set that divide `n`. -/
def divisors (A : Finset ℕ) (n : ℕ) : Finset ℕ :=
  A.filter (· ∣ n)

/-- Divisors for which every shifted query has enough reduced divisors. -/
def kept (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) : Finset ℕ :=
  (divisors A n).filter fun d => ∀ s ∈ J, U ≤ wPlus A D ((n : ℤ) + offset d s)

variable {J : Finset ℚ} {A R : Finset ℕ} {d i H Q D : ℕ} {U : ℝ}

theorem Clears.of_dvd (h : Clears J D) (hd : D ∣ d) : Clears J d := by
  obtain ⟨a, rfl⟩ := hd
  intro s hs
  have e : ((D * a : ℕ) : ℚ) * s = (((a : ℤ) * offset D s : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, h s hs, Nat.cast_mul]
    ring
  unfold offset
  rw [e, Int.floor_intCast]

theorem queries_card (h : Clears J d) (hd : 0 < d) (i : ℕ) :
    (queries J i d).card = J.card := by
  refine card_image_of_injOn fun s hs t ht he => ?_
  have eq : offset d s = offset d t := add_left_cancel he
  apply mul_left_cancel₀ (show (d : ℚ) ≠ 0 by positivity)
  rw [← h s hs, ← h t ht, eq]

theorem overlap_bound (hJ : 0 ∉ J) (hd : Clears J d)
    (hr : ∀ e ∈ R, Clears J e) (i : ℕ) :
    (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card ^ 2 := by
  let ratio := fun st : ℚ × ℚ => ⌊(d : ℚ) * st.1 / st.2⌋₊
  have sub : (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))) ⊆
      (J ×ˢ J).image ratio := by
    intro e he
    obtain ⟨her, hx⟩ := mem_filter.mp he
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hx
    obtain ⟨s, hs, es⟩ := mem_image.mp hx
    obtain ⟨t, ht, et⟩ := mem_image.mp hx'
    refine mem_image.mpr ⟨(s, t), mem_product.mpr ⟨hs, ht⟩, ?_⟩
    have ht0 : t ≠ 0 := fun h => hJ (h ▸ ht)
    have eq : offset d s = offset e t := add_left_cancel (es.trans et.symm)
    dsimp only [ratio]
    rw [← hd s hs, eq, hr e her t ht, mul_div_cancel_right₀ _ ht0, Nat.floor_natCast]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product, sq]))

theorem queries_subset (h : Clears J d)
    (hsize : ∀ s ∈ J, |(d : ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ sites H := by
  intro j hj
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
  have he := hsize s hs
  rw [← h s hs] at he
  have ho : |offset d s| ≤ (H : ℤ) := by exact_mod_cast he
  obtain ⟨lo, up⟩ := abs_le.mp ho
  refine mem_image.mpr ⟨((i : ℤ) + offset d s + H).toNat,
    mem_range.mpr ?_, ?_⟩ <;> omega

theorem kept_subset (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    kept A D J U n ⊆ A := (filter_subset _ _).trans (filter_subset _ _)

theorem divisors_card (A : Finset ℕ) (n : ℕ) :
    ((divisors A n).card : ℝ) = w A n := by
  simp only [divisors, w_nat, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem kept_card_le (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    ((kept A D J U n).card : ℝ) ≤ w A n := by
  rw [← divisors_card]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem sites_card (H : ℕ) : (sites H).card = 3 * H := by
  rw [sites, card_image_of_injective, card_range]
  intro a b h
  dsimp at h
  omega

theorem kept_eligible {n : ℕ} (hd : d ∈ kept A D J U (n + i)) (hc : Clears J d)
    (hsize : ∀ s ∈ J, |(d : ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ eligible A D H U n := by
  intro j hj
  refine mem_filter.mpr ⟨queries_subset hc hsize hi hj, ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp hd).2 s hs

theorem kept_of_eligible {n : ℕ} {M : Finset ℤ} (hd : d ∈ divisors A (n + i))
    (hM : M ⊆ eligible A D H U n) (hq : queries J i d ⊆ M) :
    d ∈ kept A D J U (n + i) := by
  refine mem_filter.mpr ⟨hd, fun s hs => ?_⟩
  have h : (i : ℤ) + offset d s ∈ queries J i d := mem_image.mpr ⟨s, hs, rfl⟩
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp (hM (hq h))).2

theorem eligible_card_le (hQ : 0 < Q) (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q)
    (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) (hU : 0 < U) (hH : 2 * Q ≤ H) (n : ℕ) :
    ((eligible A D H U n).card : ℝ) ≤ (3 * D + 1 : ℝ) * H * mass A / U := by
  rw [le_div_iff₀ hU]
  calc
    _ = ∑ _j ∈ eligible A D H U n, U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ eligible A D H U n, wPlus A D ((n : ℤ) + j) :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ sites H, wPlus A D ((n : ℤ) + j) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wPlus_nonneg ..
    _ = ∑ j ∈ range (3 * H), wPlus A D ((n : ℤ) - H + j) := by
      rw [sites, sum_image]
      · exact sum_congr rfl fun _ _ => congrArg _ (by omega)
      · intro a _ b _ he
        dsimp at he
        omega
    _ ≤ _ := by
      apply (sum_wPlus_le _ _ _ _ hQ ha hD hd).trans
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
      have e : 2 * (Q : ℝ) ≤ H := by exact_mod_cast hH
      push_cast
      linarith only [e]

end Chowla.Sample
