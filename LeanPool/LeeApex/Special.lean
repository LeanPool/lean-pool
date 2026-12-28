/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Budget

/-! Private pairs share the available capacity. Only pairs that meet
an excluded vertex incur a miss. -/

@[expose] public section

namespace Apex
open Finset

variable {n : ℕ}

open scoped Classical in
private theorem toll_row (G : Host n) (k : ℕ) (a x y : Fin n) :
    ∑ z, ∑ w, edge G a x y z w * toll G k a x y z w ≤ D G a x y := by
  calc
    _ = ∑ p ∈ avail G a x y (worst G k a x y),
          rootWt G x y p * D G a x y / C G k a x y := by
      rw [avail, fibre, sum_filter, sum_filter, Fintype.sum_prod_type]
      simp only [edge, ite_mul, one_mul, zero_mul, toll]
    _ = C G k a x y / C G k a x y * D G a x y := by
      rw [← sum_div,← sum_mul, div_mul_eq_mul_div]
      rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_right (div_self_le_one _) (D_nonneg G a x y)).trans_eq
      (one_mul _)

open scoped Classical in
theorem toll_total (G : Host n) (k : ℕ) : bill G (toll G k) ≤ mass G :=
  sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ => toll_row G k a x y

open scoped Classical in
private theorem miss_row (G : Host n) (k : ℕ) (a x y : Fin n) :
    ∑ z, ∑ w, edge G a x y z w * miss G k a x y z w ≤ 2 * k * (n : ℝ) := by
  let u := worst G k a x y
  let mark (z : Fin n) := if z ∈ u then (1 : ℝ) else 0
  have hm : ∑ z, mark z = (u.card : ℝ) := by simp [mark]
  calc
    _ ≤ ∑ z, ∑ w, (mark z + mark w) := by
      refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
      unfold edge
      split <;> by_cases hz : z ∈ u <;> by_cases hw : w ∈ u <;>
        norm_num [miss, Fresh, mark, ← show u = worst G k a x y from rfl, hz, hw]
    _ = 2 * (u.card : ℝ) * n := by
      simp only [sum_add_distrib, hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (worst_card G k a x y)) (by norm_num))
      (Nat.cast_nonneg n)

open scoped Classical in
theorem miss_total (G : Host n) (k : ℕ) : bill G (miss G k) ≤ 2 * k * (n : ℝ) ^ 4 := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, ∑ _ : Fin n, 2 * k * (n : ℝ) :=
      sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ => miss_row G k a x y
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

open scoped Classical in
theorem toll_exact {G : Host n} {k : ℕ} {a x y z w : Fin n} (he : E G a x y (z, w))
    (hf : Fresh (worst G k a x y) (z, w)) :
    C G k a x y * toll G k a x y z w = rootWt G x y (z, w) * D G a x y := by
  have hp : (z, w) ∈ avail G a x y (worst G k a x y) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩,hf⟩
  have hroot : 0 < rootWt G x y (z, w) :=
    Real.rpow_pos_of_pos (div_pos (L_pos he) (B_pos he)) _
  have hc : 0 < C G k a x y := hroot.trans_le
    (single_le_sum (f := rootWt G x y) (fun _ _ => rootWt_nonneg ..) hp)
  rw [toll, ite_eq_left hf, mul_div_cancel₀ _ hc.ne']

end Apex
