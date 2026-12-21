/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedFinite
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeletion
public import LeanPool.FonDerFlaass.AllOrders.ShiftedDeficit

/-! # Positive shifted cores with threshold from 2 to 40 -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
private theorem finite_side_phi {G : V → V → Prop} (ho : oriented G)
    {A B : Finset V} (hd : Disjoint A B)
    (X Y : ℤ) (hX : 0 < X) (hY : 0 < Y)
    (hA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ X)
    (hB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ Y) :
    phi2 (adj G) A ≤ 2 * ShiftedFinite.phi X (arcs G A) ∧
      phi2 (adj G) B ≤ 2 * ShiftedFinite.phi Y (arcs G B) := by
  rw [← coreJ_adj G A B] at hA hB
  constructor
  · apply shifted_phi2_le A X _ (adj_symm0 ho) (core_adj_arcs ho A) hX
    intro u hu
    have h := hA u hu
    rw [coreJ_deg_left (adj G) hd hu] at h
    exact le_trans (le_add_of_nonneg_right (deg_nonneg _ _ _)) h
  · apply shifted_phi2_le B Y _ (adj_symm0 ho) (core_adj_arcs ho B) hY
    intro u hu
    have h := hB u hu
    rw [coreJ_deg_right (adj G) hd hu] at h
    exact le_trans (le_add_of_nonneg_right (deg_nonneg _ _ _)) h

open scoped Classical in
theorem shiftedBest_finite {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (r s c α β : ℤ) (hr : 2 ≤ r) (hR : r ≤ 40) (hs : s = 1 ∨ s = 2)
    (ht : 0 < r - s + c) (hab : α + β = r + s) (hα : 0 < α) (hle : α ≤ β)
    (ha : (A.card : ℤ) = r - s + c + α) (hb : (B.card : ℤ) = r - s + c + β)
    (hC : (C.card : ℤ) = c) (hra : r ≤ (A.card : ℤ)) (hrb : r ≤ (B.card : ℤ))
    (hp : 0 < score G A B (r - s + c)) (hbest : bestCore G (A ∪ B ∪ C) A B (r - s + c)) :
    shiftedH3 G (A ∪ B ∪ C) (r - s + c) s + 3 * s * (s - 1) < 3 * deficit G (A ∪ B ∪ C) (r + c)
      + 6 := by
  have hc0 : 0 ≤ c := by omega
  have hc' : s = 2 → α = 1 → 1 ≤ c := by omega
  have hβ := hα.trans_le hle
  have he : err G A B < α * β := by
    unfold score at hp
    rw [ha, hb, add_sub_cancel_left, add_sub_cancel_left] at hp
    exact sub_pos.mp hp
  have hN : ((A ∪ B ∪ C).card: ℤ) = 3 * r - s + 3 * c := by
    rw [card_union_of_disjoint hc, card_union_of_disjoint hd, Nat.cast_add, Nat.cast_add]
    omega
  let X := β + (α * β - err G A B) / (r + s - 1)
  let Y := α + (α * β - err G A B) / (r + s - 1)
  have hYX : Y ≤ X := add_le_add_left hle _
  obtain ⟨hX, hY, hA, hB⟩ := coreBestCaps ho hd (r - s + c) (r + s) α β hab.symm hα hβ
    ha hb hp hbest X Y rfl rfl
  have hdeg (v : V) (hv : v ∈ A ∪ B) : deg (jj G A B) (A ∪ B) v ≤ X := by
    rcases mem_union.mp hv with hv | hv
    · exact hA v hv
    exact (hB v hv).trans hYX
  have hsym : symm0 (jj G A B) := coreJ_symm0 (adj_symm0 ho) hd
  obtain ⟨hPA, hPB⟩ := finite_side_phi ho hd X Y hX.1 hY.1 hA hB
  have hZ := shiftedZ_le (A ∪ B) X _ hsym (coreJ_arcs_adj ho hd) hX.1 hdeg
  have hZ' := shiftedZ_split ho hd X Y hA hB
  have htot := shiftedBest_total ho hd hc (r - s + c) s (r + s) α β ht hs hab.symm
    (by omega) hα hβ ha hb (by omega) hp hbest
  have hrep := shiftedBest_repair ho hd hc (r - s + c) s (r + s) α β ht hs hab.symm
    (by omega) hα hβ ha hb (by omega) hp hbest
  rw [hC] at htot hrep
  rw [← shiftedZ_eq hsym] at hrep
  obtain ⟨_, hQD, hΔ, _, _⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hab
  obtain ⟨hQ, hQ'⟩ := shifted_Qmin ho hclean hd hc r s c α β _ _ hr ha hb hC hab
    hra hrb hPA hPB
  rw [← three_mul_base r] at hQ
  refine shifted_finite_scalar r s c α β (arcs G A) (arcs G B) (miss G A B) (err G A B)
    (min (arcs G A) (arcs G B)) X Y _ _ ((3 * r - s + 3 * c) * (r + c) - arcs G (A ∪ B ∪ C))
    (shiftedZ (jj G A B) (A ∪ B)) hr hR hs hc0 hc' ht hα hab hle
    (arcs_nonneg G A) (arcs_nonneg G B) (miss_nonneg G A B) rfl he rfl rfl rfl
    (deficit_nonneg G _ _) ?_ ?_ hZ ?_ ?_ hQ' hΔ ?_ ?_ ?_ ?_
  · nlinarith only [htot]
  · nlinarith only [hrep]
  · nlinarith only [hPA, hPB, hZ']
  · nlinarith only [hQ]
  · intro l _
    have h := deficit_tangent G (A ∪ B ∪ C) (r + c) l
    rwa [hN] at h
  · intro h0
    exact shifted_deletion ho hclean hd 7 r X _ hr hra hrb h0 hQD hX.1 hdeg
  · intro _ hr5 _ ha5 hb1 hm _
    subst r
    exact shifted_exception_five ho hclean hd _ hra hrb ha5 hb1 hm hQD
  · intro _ hr8 _ ha6 hb6 hm _
    subst r
    exact shifted_exception_eight ho hclean hd _ hra hrb ha6 hb6 hm hQD

end FonDerFlaassV2
