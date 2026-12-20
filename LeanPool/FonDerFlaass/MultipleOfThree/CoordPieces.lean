/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordJump

/-! # Coord Pieces -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf
variable {V : Type}


open scoped Classical in
theorem coord_pieces {G : V → V → Prop} (S : Finset V) (n : ℤ)
    (hs : (S.card : ℤ) = 3 * n) (h : hasCore G S n) :
    ∃ (A B C : Finset V) (r α β : ℤ), S = A ∪ B ∪ C ∧ Disjoint A B ∧ Disjoint (A ∪ B) C ∧
      0 < n ∧ r = α + β ∧ 0 < α ∧ 0 < β ∧ (A.card : ℤ) = n + α ∧ (B.card : ℤ) = n + β ∧
      (C.card : ℤ) = n - r ∧ 0 < score G A B n ∧ bestCore G (A ∪ B ∪ C) A B n := by
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hp, hbest⟩ := coord_opt G S n h
  let C := S \ (A ∪ B)
  let α := (A.card : ℤ) - n
  let β := (B.card : ℤ) - n
  have hc : Disjoint (A ∪ B) C := sdiff_disjoint.symm
  have hu : A ∪ B ∪ C = S := union_sdiff_of_subset (union_subset ha hb)
  have size := card_union_of_disjoint hc
  rw [hu, card_union_of_disjoint hd] at size
  exact ⟨A, B, C, α + β, α, β, hu.symm, hd, hc, by omega, rfl, by omega, by omega,
    by omega, by omega, by omega, hp, by rw [hu]; exact hbest⟩

open scoped Classical in
theorem coord_pot_bound {G : V → V → Prop} (A B C : Finset V)
    (n r α β : ℤ) (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hc : (C.card : ℤ) = n - r) (hr : r = α + β) (hα : 0 < α) (hβ : 0 < β)
    (h : h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B) ≤
      3 * (r * α * β - r * err G A B - 2 * r * miss G A B)) :
    h3 G (A ∪ B ∪ C) n ≤ 3 * pot G A B n := by
  have hcost := mul_nonneg (show 0 ≤ n - r by omega)
    (le_min (arcs_nonneg G A) (arcs_nonneg G B))
  have hmiss := mul_nonneg (show 0 ≤ r by omega) (miss_nonneg G A B)
  have hscore : score G A B n = α * β - err G A B := by
    rw [score, ha, hb]
    ring
  rw [pot, hscore, show (A.card : ℤ) + B.card - 2 * n = r by omega]
  linarith only [h, hcost, hmiss]

open scoped Classical in
theorem coord_err_swap (G : V → V → Prop) (A B : Finset V) : err G A B = err G B A := by
  have h := score_swap G A B 0
  unfold score at h
  linarith only [h]

end Fdf
