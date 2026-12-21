/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordMultipartite
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordRound
public import Mathlib.Data.Int.Interval

/-! # Coord Existence -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_big_positive (hu : coordConditional V)
    (S : Finset V) (n : ℤ) (hs : (S.card : ℤ) = 3 * n)
    (G : V → V → Prop) (ho : oriented G)
    (hbig : 3 * (S.card : ℤ) ^ 2 < h3 G S n) : hasCore G S n := by
  by_contra h0
  let Q := (Icc (0 : ℤ) (3 * (S.card : ℤ) ^ 3)).filter fun t =>
    ∃ R : V → V → Prop, oriented R ∧ ¬hasCore R S n ∧ t = h3 R S n
  have hsize : 0 ≤ n := by omega
  have hm (R : V → V → Prop) (hor : oriented R) (hn : ¬hasCore R S n)
      (hh : 0 ≤ h3 R S n) : h3 R S n ∈ Q :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hh, coord_h3_cap S n hsize⟩, R, hor, hn, rfl⟩
  have hnon : 0 ≤ 3 * (S.card : ℤ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hG := hm G ho h0 (hnon.trans hbig.le)
  obtain ⟨t, ht, htmax⟩ := exists_max_image Q id ⟨_, hG⟩
  obtain ⟨R, hr, hn, he⟩ := (mem_filter.mp ht).2
  subst t
  have htop : h3 G S n ≤ h3 R S n := htmax _ hG
  have hg := hbig.trans_le htop
  have hmax : ∀ x ∈ S, ∀ y ∈ S, h3 (coordRemap R (coordCopy x y)) S n ≤ h3 R S n := by
    intro x _ y _
    let F := coordRemap R (coordCopy x y)
    have hf : oriented F := coord_remap_oriented hr _
    by_cases hF : hasCore F S n
    · have he' (a b : V) (ha : a ≠ y) (hb : b ≠ y) : R a b ↔ F a b := by
        simp [F, coordRemap, coordCopy, ha, hb]
      exact (coord_no_jump hu hr hf n S hs y he' hn hF).trans hg.le
    by_cases hpos : 0 ≤ h3 F S n
    · exact htmax _ (hm F hf hF hpos)
    exact (le_of_not_ge hpos).trans (hnon.trans hg.le)
  have hnp := coord_flat_nonpos hr S n hs (coord_best_flat S n hr hmax) hn
  exact (not_le_of_gt (hnon.trans_lt hg)) hnp

open scoped Classical in
theorem coord_positive (hu : ∀ X : Type, coordConditional X)
    (S : Finset V) (n : ℤ) (hs : (S.card : ℤ) = 3 * n)
    (G : V → V → Prop) (ho : oriented G)
    (hpos : 0 < h3 G S n) : hasCore G S n := by
  let T := range (3 * S.card ^ 2 + 1)
  have ht : T.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have htcard : (T.card : ℤ) = 3 * (S.card : ℤ) ^ 2 + 1 := by simp [T]
  have hst : ((S ×ˢ T).card: ℤ) = 3 * (n * T.card) := by
    rw [card_product, Nat.cast_mul, hs, mul_assoc]
  have hbig : 3 * ((S ×ˢ T).card: ℤ) ^ 2 < h3 (coordLift G) (S ×ˢ T) (n * T.card) := by
    rw [lift_h3, card_product, Nat.cast_mul]
    have ht1 : 0 < (T.card : ℤ) := by
      have h := sq_nonneg (S.card : ℤ)
      omega
    have hm : 3 * (S.card : ℤ) ^ 2 < (T.card : ℤ) * h3 G S n := by
      have hp := mul_le_mul_of_nonneg_left (show 1 ≤ h3 G S n by omega) ht1.le
      rw [mul_one] at hp
      omega
    have h := mul_lt_mul_of_pos_right hm (pow_pos ht1 2)
    linarith only [h]
  exact coord_round ho S T n ht
    (coord_big_positive (hu (V × ℕ)) _ _ hst _ (lift_oriented ho) hbig)

end Fdf
