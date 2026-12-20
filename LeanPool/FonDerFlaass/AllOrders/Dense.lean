/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Bounds
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreZ
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterDeficit

/-!
# Exact bound for dense orientations

A triple spanning a single arc contributes twice to `singleEdgeTwice`, once
for each ordering of its adjacent pair. Two integral degree penalties and
this count measure the difference from the balanced construction up to a
linear correction in the number of arcs.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
/-- Ordered triples whose only adjacent pair occupies the first two slots. -/
def singleEdgeTwice (G : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
    bit (adj G u v) * (1 - bit (adj G u w)) * (1 - bit (adj G v w))

open scoped Classical in
theorem singleEdgeTwice_nonneg (G : V → V → Prop) (S : Finset V) :
    0 ≤ singleEdgeTwice G S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (bit_nonneg _) (sub_nonneg.mpr (bit_le_one _)))
      (sub_nonneg.mpr (bit_le_one _))

open scoped Classical in
theorem singleEdgeTwice_eq (G : V → V → Prop) (ho : oriented G) (S : Finset V) :
    singleEdgeTwice G S =
      2 * (S.card : ℤ) * arcs G S - 2 * squares (adj G) S + tri6 (adj G) S := by
  have hpair : (∑ u ∈ S, ∑ v ∈ S, ∑ _w ∈ S, bit (adj G u v)) =
      (S.card : ℤ) * arcs (adj G) S := by
    simp only [arcs, deg, sum_const, nsmul_eq_mul, ← mul_sum]
  have hleft : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
      bit (adj G u v) * bit (adj G u w)) = squares (adj G) S := by
    simp only [squares, deg, ← mul_sum, ← sum_mul, pow_two]
  have hright : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
      bit (adj G u v) * bit (adj G v w)) = squares (adj G) S := by
    rw [sum_comm, ← hleft]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [show adj G v u = adj G u v by exact propext or_comm]
  calc
    singleEdgeTwice G S = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
        (bit (adj G u v) - bit (adj G u v) * bit (adj G u w) -
          bit (adj G u v) * bit (adj G v w) +
          bit (adj G u v) * bit (adj G u w) * bit (adj G v w)) := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, hpair, hleft, hright, core_adj_arcs ho]
      unfold tri6
      ring

open scoped Classical in
private theorem densePolynomial (N : ℕ) :
    let n : ℤ := ↑(N / 3)
    3 * (fdfExactBound2 N : ℤ) =
      (N : ℤ) * (3 * ((n + 1) ^ 2 - (n + 1)) + ((N : ℤ) - n) ^ 2 - ((N : ℤ) - n)) -
      (2 * n + 4) * (↑(N ^ 2 / 3 : ℕ) : ℤ) := by
  have hN : N = 3 * (N / 3) ∨ N = 3 * (N / 3) + 1 ∨ N = 3 * (N / 3) + 2 := by omega
  generalize N / 3 = k at hN ⊢
  rcases hN with h | h | h <;> subst N
  · have hsq : (3 * k) ^ 2 / 3 = 3 * k ^ 2 := by
      rw [show (3 * k) ^ 2 = 3 * (3 * k ^ 2) by ring]
      omega
    rw [cast_fdfExactBound2_mul3, hsq]
    push_cast
    ring
  · have hsq : (3 * k + 1) ^ 2 / 3 = 3 * k ^ 2 + 2 * k := by
      rw [show (3 * k + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 by ring]
      omega
    rw [cast_fdfExactBound2_mul3_add1, hsq]
    push_cast
    ring
  · have hsq : (3 * k + 2) ^ 2 / 3 = 3 * k ^ 2 + 4 * k + 1 := by
      rw [show (3 * k + 2) ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 by ring]
      omega
    rw [cast_fdfExactBound2_mul3_add2, hsq]
    push_cast
    ring

open scoped Classical in
/-- The exact count difference, valid for every oriented graph. -/
theorem fdf_exact_difference (N : ℕ) (G : Fin N → Fin N → Prop) (ho : oriented G) :
    let n : ℤ := ↑(N / 3)
    3 * (fdfExactBound2 N : ℤ) - 6 * ((FDF N G).card : ℤ) =
      3 * deficit G univ (n + 1) + deficit (adj G) univ ((N : ℤ) - n) +
      2 * singleEdgeTwice G univ +
      (2 * n + 4) * (arcs G univ - (↑(N ^ 2 / 3 : ℕ) : ℤ)) := by
  have hc := globalSum3_eq univ G ho
  rw [globalCount_eq] at hc
  dsimp only [FDF]
  rw [densePolynomial, hc, globalDeficit_eq, globalDeficit_eq, singleEdgeTwice_eq G ho,
    core_adj_arcs ho, card_univ, Fintype.card_fin]
  ring

open scoped Classical in
/-- At least `⌊N²/3⌋` arcs suffice, with no additional condition on four-cycles. -/
theorem fdf_exact_of_dense (N : ℕ) (G : Fin N → Fin N → Prop) (ho : oriented G)
    (hdense : (↑(N ^ 2 / 3 : ℕ) : ℤ) ≤ arcs G univ) :
    2 * (FDF N G).card ≤ fdfExactBound2 N := by
  let n : ℤ := ↑(N / 3)
  have hn : 0 ≤ n := Int.natCast_nonneg _
  have hcorr := mul_nonneg (show 0 ≤ 2 * n + 4 by omega) (sub_nonneg.mpr hdense)
  have he := fdf_exact_difference N G ho
  have h1 := deficit_nonneg G univ (n + 1)
  have h2 := deficit_nonneg (adj G) univ ((N : ℤ) - n)
  have h3 := singleEdgeTwice_nonneg G univ
  change 3 * (fdfExactBound2 N : ℤ) - 6 * ((FDF N G).card : ℤ) =
    3 * deficit G univ (n + 1) + deficit (adj G) univ ((N : ℤ) - n) +
    2 * singleEdgeTwice G univ + (2 * n + 4) * (arcs G univ - (↑(N ^ 2 / 3 : ℕ) : ℤ)) at he
  omega

end FonDerFlaassV2
