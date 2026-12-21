/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedZero
public import LeanPool.FonDerFlaass.AllOrders.ShiftedOrdinary

/-! # Zero Repair -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
theorem exteriorTwins_degree {G : V → V → Prop} (ho : oriented G)
    {C : Finset V} (t : ℤ) (h : ExteriorTwins G C t) (z : V) (hz : z ∈ C) :
    deg (adj G) C z ≤ t := by
  obtain ⟨U, hU, hsize, htwins⟩ := h z hz
  have hzero : deg (adj G) U z = 0 := by
    apply sum_eq_zero
    intro w hw
    have hn : ¬adj G z w := by
      intro he
      exact (adj_symm0 ho).1 z ((htwins w hw z).mp ((adj_symm0 ho).2 z w he))
    simp [bit, hn]
  have hd : Disjoint U (C\U) := sdiff_disjoint.symm
  have hu : U ∪ (C\U) = C := union_sdiff_of_subset hU
  have he : deg (adj G) C z = deg (adj G) U z + deg (adj G) (C\U) z := by
    calc
      _ = deg (adj G) (U ∪ (C\U)) z := by rw [hu]
      _ = _ := sum_union hd
  have hcard := card_union_of_disjoint hd
  rw [hu] at hcard
  have hbound := coord_deg_le (adj G) (C\U) z
  omega

open scoped Classical in
theorem zeroCore_Z {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t α β : ℤ) (hno : ¬hasCore G S t)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (hz : score G A B t = 0) :
    6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) ≤ 6 * (α + β) * err G A B := by
  obtain ⟨hA, hB⟩ := zeroCore_caps ho t α β hno hAS hBS hd hα hβ ha hb hz
  have he : err G A B = α * β := by
    unfold score at hz
    rw [ha, hb] at hz
    nlinarith only [hz]
  have hD : 0 < max α β := by omega
  have hDr : err G A B ≤ max α β * (α + β - max α β) := by
    rw [he]
    rcases le_total α β with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  have hcap (u : V) (hu : u ∈ A ∪ B) : deg (jj G A B) (A ∪ B) u ≤ max α β := by
    rcases mem_union.mp hu with hu | hu
    · exact (hA u hu).trans (le_max_right _ _)
    · exact (hB u hu).trans (le_max_left _ _)
  have hp := corePhi_total ho hd (max α β) (α + β) hD hDr hcap
  unfold phi2 at hp
  nlinarith only [hp, core_tri6_nonneg (jj G A B) (A ∪ B)]

open scoped Classical in
theorem zeroCore_repair_bound {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t s α β : ℤ) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hz : score G A B t = 0) :
    2 * shiftedH3 G (A ∪ B ∪ C) t s + shiftedExterior6 (adj G) A B C t α β+
      3 * shiftedMixed4 G A B C + 12 * t * miss G A B ≤ 0 := by
  have hZ := zeroCore_Z ho t α β hno (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) hd hα hβ hR ha hb hz
  have he : err G A B = α * β := by
    unfold score at hz
    rw [ha, hb] at hz
    nlinarith only [hz]
  have hrep := shiftedRepair_eq ho hd hc t s α β ha hb hC
  rw [he] at hZ hrep
  nlinarith only [hZ, hrep]

open scoped Classical in
theorem zeroCore_nonpos {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t s α β : ℤ) (ht : 0 < t) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hz : score G A B t = 0)
    (hE : 0 ≤ shiftedExterior6 (adj G) A B C t α β) :
    shiftedH3 G (A ∪ B ∪ C) t s ≤ 0 := by
  have h := zeroCore_repair_bound ho t s α β hno hd hc hα hβ hR ha hb hC hz
  have hM := shiftedMixed4_lower ho hd C 0 0 le_rfl
    (le_min (arcs_nonneg G A) (arcs_nonneg G B)) (Or.inl le_rfl)
  have hm := mul_nonneg ht.le (miss_nonneg G A B)
  nlinarith only [h, hE, hM, hm]

open scoped Classical in
theorem zeroCore_equality {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t s α β : ℤ) (ht : 0 < t) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hz : score G A B t = 0)
    (hE : 0 ≤ shiftedExterior6 (adj G) A B C t α β)
    (hH : shiftedH3 G (A ∪ B ∪ C) t s = 0) :
    shiftedExterior6 (adj G) A B C t α β = 0 ∧ shiftedMixed4 G A B C = 0 ∧
      miss G A B = 0 ∧
      6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B) = 6 * (α + β) * err G A B := by
  have h := zeroCore_repair_bound ho t s α β hno hd hc hα hβ hR ha hb hC hz
  have hM := shiftedMixed4_lower ho hd C 0 0 le_rfl
    (le_min (arcs_nonneg G A) (arcs_nonneg G B)) (Or.inl le_rfl)
  have hm := mul_nonneg ht.le (miss_nonneg G A B)
  rw [hH] at h
  have he : shiftedExterior6 (adj G) A B C t α β = 0 := by nlinarith only [h, hE, hM, hm]
  have hmix : shiftedMixed4 G A B C = 0 := by nlinarith only [h, hE, hM, hm]
  have hmprod : t * miss G A B = 0 := by nlinarith only [h, hE, hM, hm]
  have hmiss : miss G A B = 0 := (mul_eq_zero.mp hmprod).resolve_left (ne_of_gt ht)
  refine ⟨he, hmix, hmiss, ?_⟩
  have herr : err G A B = α * β := by
    unfold score at hz
    rw [ha, hb] at hz
    nlinarith only [hz]
  have hrep := shiftedRepair_eq ho hd hc t s α β ha hb hC
  rw [hH, he, hmix, hmiss, herr] at hrep
  rw [herr]
  nlinarith only [hrep]

open scoped Classical in
theorem zeroCore_ordinary {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t s α β : ℤ) (ht : 0 < t) (hno : ¬hasCore G (A ∪ B ∪ C) t)
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hR : 1 ≤ α + β)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hz : score G A B t = 0)
    (hdeg : ∀ z ∈ C, deg (adj G) C z ≤ t) : shiftedH3 G (A ∪ B ∪ C) t s ≤ 0 := by
  have hext := zeroCore_extend ho t hno hd hc (by omega) (by omega) hz
  have hE := shiftedExterior_ordinary (adj_symm0 ho) A B C t α β 0 ht hα hβ hd ha hb
    le_rfl (by simpa using hdeg) hext
  apply zeroCore_nonpos ho t s α β ht hno hd hc hα hβ hR ha hb hC hz
  simpa using hE

end FonDerFlaassV2
