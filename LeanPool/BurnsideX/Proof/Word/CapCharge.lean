/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.PositionedMass
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-! # Charging the two ends of a marked occurrence -/

@[expose] public section

namespace Burnside495
open Finset

theorem outside_cap_pair_charge {a b c d x y p q : ℕ} {u v : ℚ}
    (hac : a ≤ c) (hcx : c ≤ x) (hxb : x ≤ b)
    (hp : 0 < p) (hq : 0 < q)
    (hqlong : 47 * q ≤ d - c)
    (hOvP : intersection a b c d < 16 * p)
    (hOvQ : intersection a b c d < 16 * q)
    (hu : u ≤ 47)
    (hv : v ≤ (↑(x - c) : ℚ) / q)
    (hd : (↑(intersection c d x y) : ℚ) / q ≤ 15) :
    (u + (↑(intersection a b x y) : ℚ) / p) +
    (v + (↑(intersection c d x y) : ℚ) / q) ≤ 78 := by
  have hbd : b ≤ d := by
    by_contra hn
    have hsub : intersection a b c d = d - c := by
      unfold intersection
      rw [min_eq_right (le_of_lt (lt_of_not_ge hn)), max_eq_right hac]
    have hsmall : 16 * q < 47 * q := Nat.mul_lt_mul_of_pos_right
      (show 16 < 47 from Nat.lt_add_of_pos_right (show 0 < 31 from Nat.zero_lt_succ 30)) hq
    exact (not_lt_of_ge (hsmall.le.trans (hqlong.trans hsub.ge))) hOvQ
  have hsplit := crossing_parts_le_overlap (x := 0) (z := y) hac hbd hcx hxb
  have hright : intersection c d 0 x = x - c := by
    unfold intersection
    rw [min_eq_right (hxb.trans hbd), Nat.max_zero]
  rw [hright] at hsplit
  have hp' : (0 : ℚ) < p := Nat.cast_pos'.mpr hp
  have hq' : (0 : ℚ) < q := Nat.cast_pos'.mpr hq
  have hrat (k : ℕ) (h : intersection a b x y + (x - c) ≤ 16 * k) :
      (↑(intersection a b x y) : ℚ) + ↑(x - c) ≤ 16 * ↑k := by
    rw [← Nat.cast_add, ← (show ((16 : ℕ) : ℚ) = 16 from rfl), ← Nat.cast_mul]
    exact Nat.cast_le.mpr h
  have hs := split_overlap (Nat.cast_nonneg' (α := ℚ) _) (Nat.cast_nonneg' (α := ℚ) _)
    hp' hq' (hrat p (hsplit.trans hOvP.le)) (hrat q (hsplit.trans hOvQ.le))
  have hsum : (↑(intersection a b x y) : ℚ) / p + v ≤ 16 :=
    (add_le_add_right hv _).trans hs
  calc
    _ = u + ((↑(intersection a b x y) : ℚ) / p + v) +
        (↑(intersection c d x y) : ℚ) / q := by rw [add_assoc, ← add_assoc ((↑(intersection a b x
            y) : ℚ) / p), ← add_assoc u]
    _ ≤ 47 + 16 + 15 := add_le_add (add_le_add hu hsum) hd
    _ = 78 := by
      change ((47 : ℕ) : ℚ) + ((16 : ℕ) : ℚ) + ((15 : ℕ) : ℚ) = ((78 : ℕ) : ℚ)
      rw [← Nat.cast_add, ← Nat.cast_add]

/-- Charge a free cap jointly with the outside residuals at its near cut. -/
theorem outside_cap_family_charge {ι : Type*}
    (S : Finset ι) (l r p : ι → ℕ) (u : ι → ℚ) (x y : ℕ) (hxy : x < y)
    (hp : ∀ i ∈ S, 0 < p i)
    (hlong : ∀ i ∈ S, 47 * p i ≤ r i - l i)
    (hCap : ∀ i ∈ S, (↑(intersection (l i) (r i) x y) : ℚ) / p i ≤ 15)
    (hOv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      intersection (l i) (r i) (l j) (r j) < 16 * p i ∧
      intersection (l i) (r i) (l j) (r j) < 16 * p j)
    (hu : ∀ i ∈ S, u i ≤ 47 ∧ u i ≤ (↑(x - l i) : ℚ) / p i)
    (hZero : ∀ i ∈ S, ¬ (l i < x ∧ x < r i) → u i ≤ 0)
    (hCapCard : (S.filter (fun i => max (l i) x < min (r i) y)).card ≤ 2) :
    S.sum u + (∑ i ∈ S, (↑(intersection (l i) (r i) x y) : ℚ) / p i) ≤ 78 := by
  classical
  let V := S.filter (fun i => max (l i) x < min (r i) y)
  let U := S.filter (fun i => l i < x ∧ x < r i)
  let g := fun i => (↑(intersection (l i) (r i) x y) : ℚ) / p i
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hUV : U ⊆ V := by
    intro i hi
    obtain ⟨hmem, hlx, hxr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem, (max_eq_right hlx.le).symm ▸ lt_min hxr hxy⟩
  have hsumU : S.sum u ≤ U.sum u := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hUS
    intro i hi hn
    exact hZero i hi (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))
  have hsumV : S.sum g = V.sum g := by
    symm
    apply Finset.sum_subset hVS
    intro i hi hn
    have hle : min (r i) y ≤ max (l i) x :=
      le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))
    dsimp [g, intersection]
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_div]
  rw [show (∑ i ∈ S, (↑(intersection (l i) (r i) x y) : ℚ) / p i) = S.sum g from rfl, hsumV]
  apply (add_le_add_left hsumU _).trans
  by_cases hFew : U.card ≤ 1
  · have hU : U.sum u ≤ 47 := by
      calc
        _ ≤ ∑ _i ∈ U, (47 : ℚ) := Finset.sum_le_sum (fun i hi => (hu i (hUS hi)).1)
        _ = (U.card : ℚ) * 47 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          nth_rw 2 [← one_mul (47 : ℚ)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFew) ((Nat.cast_nonneg' (α := ℚ) 47))
    have hV : V.sum g ≤ 30 := by
      calc
        _ ≤ ∑ _i ∈ V, (15 : ℚ) := Finset.sum_le_sum (fun i hi => hCap i (hVS hi))
        _ = (V.card : ℚ) * 15 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℚ) * 15 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCapCard)
            ((Nat.cast_nonneg' (α := ℚ) 15))
        _ = 30 := by change ((2 : ℕ) : ℚ) * ↑(15 : ℕ) = ↑(30 : ℕ); rw [← Nat.cast_mul]
    exact (add_le_add hU hV).trans (show (47 : ℚ) + 30 ≤ 78 from
      (show (47 : ℚ) + 30 = ↑(77 : ℕ) by
        change ((47 : ℕ) : ℚ) + ↑(30 : ℕ) = ↑(77 : ℕ); rw [← Nat.cast_add]) ▸
          Nat.cast_le.mpr (Nat.le_add_right 77 1))
  · have hTwo : U.card = 2 := le_antisymm ((Finset.card_le_card hUV).trans hCapCard)
      (Nat.succ_le_of_lt (lt_of_not_ge hFew))
    have hEq : U = V := Finset.eq_of_subset_of_card_le hUV (hTwo ▸ hCapCard)
    obtain ⟨i,j,hij,hIJ⟩ := Finset.card_eq_two.mp hTwo
    have hUi : i ∈ U := hIJ ▸ Finset.mem_insert_self i {j}
    have hUj : j ∈ U := hIJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hpair (a b : ι) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) (hab : l a ≤ l b) :
        (u a + g a) + (u b + g b) ≤ 78 := by
      have h := hOv a (hUS ha) b (hUS hb) hne
      exact outside_cap_pair_charge hab (Finset.mem_filter.mp hb).2.1.le
        (Finset.mem_filter.mp ha).2.2.le (hp a (hUS ha)) (hp b (hUS hb))
        (hlong b (hUS hb)) h.1 h.2 (hu a (hUS ha)).1 (hu b (hUS hb)).2 (hCap b (hUS hb))
    rw [← hEq, hIJ, Finset.sum_insert (Finset.notMem_singleton.mpr hij),
      Finset.sum_singleton, Finset.sum_insert (Finset.notMem_singleton.mpr hij),
          Finset.sum_singleton]
    rcases le_total (l i) (l j) with h | h
    · rw [add_add_add_comm]
      exact hpair i j hUi hUj hij h
    · rw [add_comm (u i), add_comm (g i), add_add_add_comm]
      exact hpair j i hUj hUi hij.symm h

end Burnside495
