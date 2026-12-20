/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit

/-!
# A positive core with one side below the directed threshold

For shift two and an empty exterior, a side of size r − 1 can occur.
The tangent at one and the exact arc count suffice even at r = 3.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {A B : Finset V}

open scoped Classical in
theorem shiftedBest_short_side (ho : oriented G) (_hclean : clean G)
    (hd : Disjoint A B) (r : ℤ) (hr : 3 ≤ r)
    (ha : (A.card : ℤ) = r - 1) (hb : (B.card : ℤ) = 2 * r - 1)
    (hp : 0 < score G A B (r - 2)) (hbest : bestCore G (A ∪ B) A B (r - 2)) :
    shiftedH3 G (A ∪ B) (r - 2) 2 + 6 < 3 * deficit G (A ∪ B) r + 6 := by
  have hh := shiftedBest_total ho hd (C:=∅) (by simp) (r - 2) 2 (r + 2) 1 (r + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp; omega) hp (by simpa using hbest)
  simp only [union_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hh
  have he : err G A B < r + 1 := by
    rw [score, ha, hb] at hp
    linarith only [hp]
  have harcs : arcs G (A ∪ B) = (r - 1) * (2 * r - 1) + err G A B - 2 * miss G A B := by
    have hl := links_missing G A B
    rw [ha, hb] at hl
    rw [arcs_union ho A B hd, err]
    linarith only [hl]
  have hD := deficit_tangent G (A ∪ B) r 1
  rw [card_union_of_disjoint hd, Nat.cast_add, ha, hb, harcs] at hD
  have hgap : 3 * ((r - 1) * (r - 2) + (r - 4) * err G A B + 2 * r * miss G A B) ≤
      3 * deficit G (A ∪ B) r - (shiftedH3 G (A ∪ B) (r - 2) 2 + 6) := by
    nlinarith only [hD, hh]
  have hm := mul_nonneg (show 0 ≤ 2 * r by omega) (miss_nonneg G A B)
  by_cases h : r = 3
  · subst r
    omega
  · have h1 := mul_nonneg (show 0 ≤ r - 1 by omega) (show 0 ≤ r - 2 by omega)
    have h2 := mul_nonneg (show 0 ≤ r - 4 by omega) (err_nonneg G A B)
    linarith only [hgap, h1, h2, hm]

end FonDerFlaassV2
