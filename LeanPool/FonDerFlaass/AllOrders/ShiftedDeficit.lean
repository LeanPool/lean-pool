/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import LeanPool.FonDerFlaass.AllOrders.ShiftedPositive
public import LeanPool.FonDerFlaass.AllOrders.ShiftedCheck
public import LeanPool.FonDerFlaass.MultipleOfThree

/-! # Shifted Deficit -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem integer_gap_nonneg (d : ℤ) : 0 ≤ d * (d - 1) := by
  by_cases h : 1 ≤ d
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

open scoped Classical in
theorem deficit_tangent (G : V → V → Prop) (S : Finset V) (L l : ℤ) :
    l * (2 * ((S.card : ℤ) * L - arcs G S) - (S.card : ℤ) * (l + 1)) ≤ deficit G S L := by
  have h := deficit_nonneg G S (L - l)
  rw [globalDeficit_eq] at h ⊢
  linarith only [h]

open scoped Classical in
theorem deficit_cauchy (G : V → V → Prop) (S : Finset V) (L : ℤ) :
    ((S.card : ℤ) * L - arcs G S) ^ 2≤
      (S.card : ℤ) * (deficit G S L + ((S.card : ℤ) * L - arcs G S)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℤ)) (deg G S)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  change arcs G S ^ 2 ≤ (S.card : ℤ) * squares G S at h
  rw [globalDeficit_eq]
  linarith only [h]

open scoped Classical in
theorem oriented_arcs_bound {G : V → V → Prop} (ho : oriented G) (S : Finset V) :
    2 * arcs G S ≤ (S.card : ℤ) * ((S.card : ℤ) - 1) := by
  have h := sum_le_sum (s:=S) fun u hu => irreflexive_deg_bound (adj_symm0 ho).1 S u hu
  simp only [sum_const, nsmul_eq_mul] at h
  change arcs (adj G) S ≤ _ at h
  rwa [core_adj_arcs ho S] at h

open scoped Classical in
/-- An exterior vertex contributes at most one to a core out-degree. -/
theorem qsum_le_deficit (G : V → V → Prop) (U C : Finset V) (n r : ℤ)
    (hc : Disjoint U C) (hC : (C.card : ℤ) ≤ n - r) :
    qsum G U r ≤ deficit G (U ∪ C) n := by
  unfold deficit qsum
  rw [sum_union hc]
  have h1 : (∑ v ∈ U, cost r (deg G U v)) ≤
      ∑ v ∈ U, (n - deg G (U ∪ C) v) * (n - deg G (U ∪ C) v - 1) := by
    apply sum_le_sum
    intro v _
    have hde : deg G (U ∪ C) v = deg G U v + deg G C v := by
      unfold deg
      exact sum_union hc
    have hh := coord_deg_le G C v
    have hh' : r - deg G U v ≤ n - deg G (U ∪ C) v := by omega
    unfold cost
    by_cases h : 1 ≤ r - deg G U v
    · rw [max_eq_right (by omega), max_eq_right (by omega)]
      exact mul_le_mul hh' (by omega) (by omega) (by omega)
    · rw [max_eq_left (by omega : r - 1 - deg G U v ≤ 0), mul_zero]
      exact integer_gap_nonneg _
  refine h1.trans (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun v _ => integer_gap_nonneg (n - deg G (U ∪ C) v)

open scoped Classical in
theorem shifted_deficit_chain {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (r s c α β : ℤ) (ha : (A.card : ℤ) = r - s + c + α) (hb : (B.card : ℤ) = r - s + c + β)
    (hC : (C.card : ℤ) = c) (hr : α + β = r + s) :
    0 ≤ qsum G (A ∪ B) r ∧ qsum G (A ∪ B) r ≤ deficit G (A ∪ B ∪ C) (r + c) ∧
    2 * (r * (3 * r - s) - (r - s + α) * (r - s + β) - err G A B) + c * (2 * s + 1 - c) + 4
      * miss G A B≤
      2 * ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C)) ∧
    3 * r ^ 2 + 2 * r * s - s ^ 2 + 4 * c * s - 2 * c ^ 2 + 2 * c - 4 * err G A B≤
      4 * ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C)) ∧
    ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C)) ^ 2≤
      (3 * r - s + 3 * c) * (deficit G (A ∪ B ∪ C) (r + c)+
        ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C))) := by
  have hAB : ((A ∪ B).card : ℤ) = 3 * r - s + 2 * c := by
    rw [card_union_of_disjoint hd, Nat.cast_add, ha, hb]
    omega
  have hTot : ((A ∪ B ∪ C).card : ℤ) = 3 * r - s + 3 * c := by
    rw [card_union_of_disjoint hc, Nat.cast_add, hAB, hC]
    ring
  have hstrong : 2 * (r * (3 * r - s) - (r - s + α) * (r - s + β) - err G A B)+
      c * (2 * s + 1 - c) + 4 * miss G A B ≤ 2 * ((3 * r - s + 3 * c) * (r + c) - arcs G
        (A ∪ B ∪ C)) := by
    have hcAr := oriented_arcs_bound ho C
    rw [hC] at hcAr
    have habAr := arcs_union ho A B hd
    have hallAr := arcs_union ho (A ∪ B) C hc
    have hm := links_missing G A B
    rw [ha, hb] at hm
    have hmCross := links_missing G (A ∪ B) C
    have hm0 := miss_nonneg G (A ∪ B) C
    rw [hAB, hC] at hmCross
    have hcSum : c * (α + β) = c * (r + s) := by rw [hr]
    unfold err
    nlinarith only [hcAr, habAr, hallAr, hm, hmCross, hm0, hcSum]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (le_max_left ..), ?_, hstrong, ?_, ?_⟩
  · exact qsum_le_deficit G (A ∪ B) C (r + c) r hc (by omega)
  · have hsq : (α + β) ^ 2 = (r + s) ^ 2 := by rw [hr]
    have hprod : (r - s) * (α + β) = (r - s) * (r + s) := by rw [hr]
    have hm := miss_nonneg G A B
    nlinarith only [hstrong, hsq, hprod, hm, sq_nonneg (α - β)]
  · have hh := deficit_cauchy G (A ∪ B ∪ C) (r + c)
    rwa [hTot] at hh

open scoped Classical in
theorem shifted_directed (V : Type) : coordDirected V := by
  intro G A B r ho hc hd hr ha hb
  exact qsum_clone_bounds A B r ho hc hd hr ha hb
    (fun R hor hcl hzero => qsum_ferrers R A B r hor hcl hd hr ha hb hzero)

open scoped Classical in
theorem three_mul_base (r : ℤ) : 3 * ShiftedFinite.base r = r * (r - 1) * (2 * r - 1) := by
  have hd : (3 : ℤ) ∣ r * (r - 1) * (2 * r - 1) := by
    have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hm) (r - 1)) (2 * r - 1)
    · have hh : (r - 1) % 3 = 0 := by omega
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hh) r) (2 * r - 1)
    · have hh : (2 * r - 1) % 3 = 0 := by omega
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hh) (r * (r - 1))
  exact Int.mul_ediv_cancel' hd

open scoped Classical in
theorem shifted_Qmin {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (r s c α β PA PB : ℤ) (hr2 : 2 ≤ r)
    (ha : (A.card : ℤ) = r - s + c + α) (hb : (B.card : ℤ) = r - s + c + β)
    (hC : (C.card : ℤ) = c) (hr : α + β = r + s)
    (hra : r ≤ (A.card : ℤ)) (hrb : r ≤ (B.card : ℤ))
    (hPA : phi2 (adj G) A ≤ 2 * PA) (hPB : phi2 (adj G) B ≤ 2 * PB) :
    r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * err G A B-
      3 * (3 * r - s - 2 + 2 * c) * min (arcs G A) (arcs G B) ≤ 3 * deficit G (A ∪ B ∪ C) (r + c) ∧
    ShiftedFinite.base r - 2 * (r - 1) * err G A B-
      min ((r - s + c + β - 2) * arcs G A + PA) ((r - s + c + α - 2) * arcs G B + PB)≤
        deficit G (A ∪ B ∪ C) (r + c) := by
  obtain ⟨_, hQD, _, _, _⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hr
  obtain ⟨hqB, hQB⟩ := shifted_directed V G A B r ho hclean hd hr2 hra hrb
  obtain ⟨hqA, hQA⟩ := shifted_directed V G B A r ho hclean hd.symm hr2 hrb hra
  rw [union_comm B A, coord_err_swap G B A] at hqA hQA
  have hsize : (A.card : ℤ) + B.card - 2 = 3 * r - s - 2 + 2 * c := by omega
  have hsize' : (B.card : ℤ) + A.card - 2 = 3 * r - s - 2 + 2 * c := by omega
  rw [hsize] at hqB
  rw [hsize'] at hqA
  rw [hb] at hQA
  rw [ha] at hQB
  constructor
  · rcases le_total (arcs G A) (arcs G B) with hle | hle
    · rw [min_eq_left hle]
      linarith only [hqA, hQD]
    · rw [min_eq_right hle]
      linarith only [hqB, hQD]
  · have hbase := three_mul_base r
    rcases le_total ((r - s + c + β - 2) * arcs G A + PA)
      ((r - s + c + α - 2) * arcs G B + PB) with hle | hle
    · rw [min_eq_left hle]
      nlinarith only [hQA, hQD, hPA, hbase]
    · rw [min_eq_right hle]
      nlinarith only [hQB, hQD, hPB, hbase]

end FonDerFlaassV2
