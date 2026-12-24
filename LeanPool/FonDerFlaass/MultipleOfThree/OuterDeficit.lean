/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoordJump
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPairs

/-! # Outer Deficit -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Fdf

variable {V : Type}

open scoped Classical in
private theorem outer_disc_nonneg (d : ℤ) : 0 ≤ d * (d - 1) := by
  by_cases h : 1 ≤ d
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

open scoped Classical in
theorem deficit_nonneg (G : V → V → Prop) (S : Finset V) (n : ℤ) :
    0 ≤ deficit G S n :=
  sum_nonneg fun u _ => outer_disc_nonneg (n - deg G S u)

open scoped Classical in
private theorem outer_deficitJ (S : Finset V) (f : V → ℤ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, f u ^ 2 := by
  have hp : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => sq_nonneg _
  have he : (∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2) =
      2 * ((S.card : ℤ) * ∑ u ∈ S, f u ^ 2) - 2 * (∑ u ∈ S, f u) ^ 2 := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ S, (f u ^ 2 + f v ^ 2 - 2 * (f u * f v)) :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ←mul_sum, ←sum_mul]
        ring
  omega

open scoped Classical in
theorem deficit_chain {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hC : (C.card : ℤ) = n - r) (hr : α + β = r) :
    0 ≤ qsum G (A ∪ B) r ∧
    qsum G (A ∪ B) r ≤ deficit G (A ∪ B ∪ C) n ∧
    3 * r ^ 2 - 4 * err G A B - 2 * (n - r) ^ 2 ≤ 4 * (3 * n ^ 2 - arcs G (A ∪ B ∪ C)) ∧
    (3 * n ^ 2 - arcs G (A ∪ B ∪ C)) ^ 2 ≤
      3 * n * (deficit G (A ∪ B ∪ C) n + (3 * n ^ 2 - arcs G (A ∪ B ∪ C))) := by
  classical
  have hAB : ((A ∪ B).card : ℤ) = 2 * n + r := by
    rw [card_union_of_disjoint hd, Nat.cast_add]
    omega
  have hTot : ((A ∪ B ∪ C).card : ℤ) = 3 * n := by
    rw [card_union_of_disjoint hc, Nat.cast_add]
    omega
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (le_max_left ..), ?_, ?_, ?_⟩
  · unfold deficit qsum
    rw [sum_union hc]
    have h1 : (∑ v ∈ A ∪ B, cost r (deg G (A ∪ B) v)) ≤
        ∑ v ∈ A ∪ B, (n - deg G (A ∪ B ∪ C) v) * (n - deg G (A ∪ B ∪ C) v - 1) := by
      apply sum_le_sum
      intro v _
      have hde : deg G (A ∪ B ∪ C) v = deg G (A ∪ B) v + deg G C v := by
        unfold deg
        exact sum_union hc
      have hh := coord_deg_le G C v
      have hh' : r - deg G (A ∪ B) v ≤ n - deg G (A ∪ B ∪ C) v := by omega
      unfold cost
      by_cases h : 1 ≤ r - deg G (A ∪ B) v
      · rw [max_eq_right (by omega), max_eq_right (by omega)]
        exact mul_le_mul hh' (by omega) (by omega) (by omega)
      · rw [max_eq_left (by omega : r - 1 - deg G (A ∪ B) v ≤ 0), mul_zero]
        exact outer_disc_nonneg _
    refine h1.trans (le_add_of_nonneg_right ?_)
    exact sum_nonneg fun v _ => outer_disc_nonneg (n - deg G (A ∪ B ∪ C) v)
  · have hbnd (X Y : Finset V) : links G X Y ≤ (X.card : ℤ) * Y.card := by
      have hh := miss_nonneg G X Y
      linarith only [links_missing G X Y, hh]
    have hcAr : 2 * arcs G C ≤ (n - r) ^ 2 := by
      have x := hbnd C C
      rw [links_diag ho, hC] at x
      simpa [pow_two] using x
    have habAr := arcs_union ho A B hd
    have hallAr := arcs_union ho (A ∪ B) C hc
    have hm := links_missing G A B
    have hcross := hbnd (A ∪ B) C
    rw [hAB, hC] at hcross
    rw [ha, hb] at hm
    have he := err_nonneg G A B
    have hm0 := miss_nonneg G A B
    unfold err at *
    nlinarith only [hcAr, habAr, hallAr, hm, hcross, hm0, sq_nonneg (α - β),
      show (α + β) ^ 2 = r ^ 2 by rw [hr], show n * (α + β) = n * r by rw [hr]]
  · let T := A ∪ B ∪ C
    let f := fun u => n - deg G T u
    have he : (∑ u ∈ T, f u) = 3 * n ^ 2 - arcs G T := by
      unfold f arcs
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hTot]
      ring
    have hJ := outer_deficitJ T f
    rw [he, hTot] at hJ
    convert hJ using 2
    calc
      deficit G T n + (3 * n ^ 2 - arcs G T) = deficit G T n+∑ u ∈ T, f u := by rw [he]
      _ = ∑ u ∈ T, f u ^ 2 := by
        unfold deficit
        rw [← sum_add_distrib]
        exact sum_congr rfl fun u _ => by dsimp [f]; ring

end Fdf
