/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit
public import LeanPool.FonDerFlaass.AllOrders.ShiftedScalar

/-! # Shifted Large -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem shiftedBest_large {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (r s c α β : ℤ) (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2) (hab : α + β = r + s)
    (hα : 0 < α) (hβ : 0 < β)
    (ha : (A.card : ℤ) = r - s + c + α) (hb : (B.card : ℤ) = r - s + c + β)
    (hC : (C.card : ℤ) = c) (hra : r ≤ (A.card : ℤ)) (hrb : r ≤ (B.card : ℤ))
    (hp : 0 < score G A B (r - s + c)) (hbest : bestCore G (A ∪ B ∪ C) A B (r - s + c)) :
    shiftedH3 G (A ∪ B ∪ C) (r - s + c) s + 3 * s * (s - 1) ≤ 3 * deficit G (A ∪ B ∪ C) (r
      + c) := by
  have hc0 : 0 ≤ c := by omega
  have ht : 0 < r - s + c := by omega
  have htot := shiftedBest_total ho hd hc (r - s + c) s (r + s) α β ht hs hab.symm
    (by omega) hα hβ ha hb (by omega) hp hbest
  have hm : 0 ≤ 2 * (r - s + c) * miss G A B :=
    mul_nonneg (by omega) (miss_nonneg G A B)
  have hH : shiftedH3 G (A ∪ B ∪ C) (r - s + c) s + 3 * s * (s - 1)+
      6 * c * min (arcs G A) (arcs G B) ≤ 3 * ((r - s) * (α * β - err G A B) + s * (s - 1)) := by
    rw [hC] at htot
    nlinarith only [htot, hm]
  obtain ⟨_, hQD, _, hΔ, hJ⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hab
  have hk : 0 ≤ min (arcs G A) (arcs G B) := le_min (arcs_nonneg G A) (arcs_nonneg G B)
  have he : 2 * min (arcs G A) (arcs G B) ≤ err G A B := by
    have hka := min_le_left (arcs G A) (arcs G B)
    have hkb := min_le_right (arcs G A) (arcs G B)
    have hm := miss_nonneg G A B
    unfold err
    omega
  have hQ : r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B-
      3 * (3 * r - s - 2 + 2 * c) * min (arcs G A) (arcs G B) ≤ 3 * deficit G (A ∪ B ∪ C) (r
        + c) := by
    obtain ⟨hqB, _⟩ := shifted_directed V G A B r ho hclean hd (by omega) hra hrb
    obtain ⟨hqA, _⟩ := shifted_directed V G B A r ho hclean hd.symm (by omega) hrb hra
    rw [union_comm B A, coord_err_swap G B A] at hqA
    rw [show (B.card : ℤ) + A.card - 2 = 3 * r - s - 2 + 2 * c by omega] at hqA
    rw [show (A.card : ℤ) + B.card - 2 = 3 * r - s - 2 + 2 * c by omega] at hqB
    rcases le_total (arcs G A) (arcs G B) with hle | hle
    · rw [min_eq_left hle]
      linarith only [hqA, hQD]
    · rw [min_eq_right hle]
      linarith only [hqB, hQD]
  exact shifted_large_scalar r s c α β (err G A B) (min (arcs G A) (arcs G B))
    (shiftedH3 G (A ∪ B ∪ C) (r - s + c) s + 3 * s * (s - 1)) (deficit G (A ∪ B ∪ C) (r + c))
    ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C)) hr hs hc0 hab hk he
    (deficit_nonneg G _ _) hH hQ hΔ hJ

end FonDerFlaassV2
