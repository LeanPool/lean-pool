/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedShortFlow
public import LeanPool.FonDerFlaass.AllOrders.ShiftedTiny

/-!
# Small shifted cores and the equality case for maximal zero cores
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type}

open scoped Classical in
theorem shiftedExterior_short {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β : ℤ) (ht : 0 < t) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : ((α = 0 ∧ β = 1 ∧ 4 ≤ t ∧ (C.card : ℤ) = t + 3 ∧ ∀ i ∈ C, 1 ≤ outerDelta R A B t i) ∨
      (0 ≤ α ∧ 0 ≤ β ∧ α + β = 2 ∧ (C.card : ℤ) = t + 2) ∨
      (α = 1 ∧ β = 4 ∧ 2 ≤ t ∧ (C.card : ℤ) = t + 3)))
    (hext : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ i ∈ U, 2 * outerDelta R A B t i)+
        ∑ i ∈ U, ∑ j ∈ U, outerBias R (outerType R A B) i j) :
    0 ≤ shiftedExterior6 R A B C t α β := by
  let q := (C.card : ℤ) - 1
  have hshape : shiftedShape t α β q := by
    unfold shiftedShape q
    rcases hC with h|h|h <;> omega
  have h1 : α + β = 1 → ∀ i ∈ C, 1 ≤ outerDelta R A B t i := by
    intro h
    rcases hC with h'|h'|h'
    · exact h'.2.2.2.2
    · omega
    · omega
  exact (shifted_short_flow hr A B C t α β q ht (by omega) (by omega) hd ha hb
    (by unfold q; omega) le_rfl hshape h1 hext).1

open scoped Classical in
private theorem size_zero_type {R : V → V → Prop} {A B : Finset V} {i : V}
    (h : outerSize R A B i = 0) : outerType R A B i := by
  unfold outerSize at h
  rw [abs_eq_zero] at h
  unfold outerType
  omega

open scoped Classical in
private theorem single_sign {R : V → V → Prop} {A B C : Finset V}
    (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (ht : t = 1) (hα : 0 ≤ α) (hab : α ≤ β) (hR : α + β = 2)
    (hpos : ∀ i ∈ C, 1 ≤ outerDelta R A B t i)
    (hpoint : ∀ i ∈ C, outerOpp C (outerType R A B) i < outerDelta R A B t i →
      outerSize R A B i = 0) :
    ∀ i ∈ C, outerType R A B i ∧ outerSize R A B i = 0 := by
  have hsign (i : V) (hi : i ∈ C) : outerType R A B i ↔ α = 1 := by
    have hh := hpos i hi
    rw [shifted_delta_formula R A B t α β ha hb] at hh
    have hx : 0 ≤ outerSize R A B i := abs_nonneg _
    by_cases h : outerType R A B i
    · rw [ite_eq_left h] at hh
      exact iff_of_true h (by omega)
    · rw [ite_eq_right h] at hh
      have he : outerSize R A B i ≠ 0 := fun h0 => h (size_zero_type h0)
      exact iff_of_false h (by omega)
  intro i hi
  have ho : outerOpp C (outerType R A B) i = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp only [Fdf.bit, hsign i hi, hsign j hj, iff_self, not_true_eq_false, ↓reduceIte]
  have h0 := hpoint i hi (ho.trans_lt (hpos i hi))
  exact ⟨size_zero_type h0, h0⟩

open scoped Classical in
private theorem no_selected_star {P : V → Prop} {C : Finset V} {i : V}
    (hi : i ∈ C) (hc : 1 < C.card)
    (h : ∀ j ∈ C, i ≠ j → ¬(P i ↔ P j) ∧ 1 < outerOpp C P j) : False := by
  have he : (C.erase i).Nonempty := card_pos.mp (by have := card_erase_add_one hi; omega)
  obtain ⟨j, hj⟩ := he
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  obtain ⟨hp, ho⟩ := h j hj hne.symm
  apply not_lt_of_ge _ ho
  calc
    _ ≤ ∑ k ∈ C, if i = k then (1 : ℤ) else 0 := by
      refine sum_le_sum fun k hk => ?_
      by_cases hik : i = k
      · rw [ite_eq_left hik]
        exact bit_le_one _
      have hp' := (h k hk hik).1
      have hsame : P j ↔ P k := by tauto
      simp [Fdf.bit, hik, hsame]
    _ = 1 := by rw [sum_ite_eq, ite_eq_left hi]

open scoped Classical in
private theorem tight_small_zero {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β q : ℤ) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hα : 0 ≤ α) (hab : α ≤ β)
    (hq : 0 < q) (hqC : (C.card : ℤ) - 1 ≤ q)
    (hq2 : q < 2 * t ∨ (t = 1 ∧ α + β = 2))
    (hpos : ∀ i ∈ C, 1 ≤ outerDelta R A B t i)
    (hpoint : ∀ i ∈ C, (0 < outerSmall R A B i → deg R C i = q) ∧
        (outerOpp C (outerType R A B) i < outerDelta R A B t i → outerSize R A B i = 0))
    (hpair : ∀ i ∈ C, ∀ j ∈ C, R i j → ShortEdgeTight R A B C t α β q i j) :
    ∀ i ∈ C, outerSmall R A B i = 0 := by
  intro i hi
  by_contra! hne
  have hu (v : V) : 0 ≤ outerSmall R A B v :=
    le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
  have hp : 0 < outerSmall R A B i := lt_of_le_of_ne (hu i) (Ne.symm hne)
  have he := (hpoint i hi).1 hp
  have hh := short_degree hr C i hi
  have hc : 1 < C.card := by omega
  have hfull := hh.2 (by omega)
  apply no_selected_star (P:=outerType R A B) hi hc
  intro j hj hij
  have he' := hfull j hj hij
  have hp' := hpair i hi j hj he'
  rcases hq2 with hq'|⟨ht', hR'⟩
  · have hdiff : ¬(outerType R A B i ↔ outerType R A B j) := by
      intro h
      have hsum := (hp'.1 h).1 hq'
      have := hu j
      omega
    exact ⟨hdiff, lt_of_le_of_lt (hpos j hj) ((hp'.2 hdiff).2 hq')⟩
  · have hsign := single_sign t α β ha hb ht' hα hab hR' hpos
      (fun v hv => (hpoint v hv).2)
    have hsame := iff_of_true (hsign i hi).1 (hsign j hj).1
    have heq := (hp'.1 hsame).2 (by simp [outerLamb, outerWeight, (hsign i hi).2]; omega)
    have hl := short_same_lower hd t α β ha hb i j he' hsame
    rw [ite_eq_left (hsign i hi).1] at hl
    have hle := (le_add_of_nonneg_right (abs_nonneg _)).trans hl
    exfalso
    change outerPair R (A ∪ B) t (α + β) i j + (outerSmall R A B i + outerSmall R A B j) ≤ 0 at heq
    omega

open scoped Classical in
private theorem short_full {R : V → V → Prop} {T : Finset V} {i : V}
    (h : outerMiss R T i = 0) {v : V} (hv : v ∈ T) : R i v := by
  by_contra hn
  have hmem : v ∈ outerMissingSet R T i := mem_filter.mpr ⟨hv, hn⟩
  have hcard := card_pos.mpr ⟨v, hmem⟩
  rw [← outerMissingSet_card] at h
  omega

open scoped Classical in
private theorem pure_nonneg {R : V → V → Prop}
    (A B C : Finset V) (t α β : ℤ) (ht : 0 < t)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) (hR : 1 ≤ α + β)
    (hpos : ∀ i ∈ C, 1 ≤ outerDelta R A B t i)
    (hf : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ outerPair R (A ∪ B) t (α + β) i j) :
    0 ≤ shiftedExterior6 R A B C t α β ∧
      (shiftedExterior6 R A B C t α β ≤ 0 →
        (∀ i ∈ C, ∀ v ∈ A ∪ B, R i v) ∧ (∀ i ∈ C, ∀ j ∈ C, ¬R i j)) := by
  have hpoint (i : V) (hi : i ∈ C) :
      outerSize R A B i + outerSmall R A B i ≤ outerPoint R A B t α β i := by
    rw [shifted_point_formula R A B t α β ha hb]
    have hx : 0 ≤ outerSize R A B i := abs_nonneg _
    have hu : 0 ≤ outerSmall R A B i := le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
    linarith only [mul_le_mul_of_nonneg_left (hpos i hi) hx,
      mul_nonneg (show 0 ≤ 2 * t - 1 by omega) hu]
  have hp (i : V) (hi : i ∈ C) : 0 ≤ outerPoint R A B t α β i :=
    (add_nonneg (abs_nonneg _) (le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _))).trans
      (hpoint i hi)
  have hrow (i : V) (hi : i ∈ C) : 0 ≤ ∑j ∈ C, outerPair R (A ∪ B) t (α + β) i j :=
    sum_nonneg (hf i hi)
  have hsum := sum_nonneg hp
  have hsum' := sum_nonneg hrow
  have hodd : 0 ≤ coreOdd6 R C :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Fdf.bit_nonneg _
  unfold shiftedExterior6
  refine ⟨by omega, fun h => ?_⟩
  have hfull (i : V) (hi : i ∈ C) (v : V) (hv : v ∈ A ∪ B) : R i v := by
    have he := (hpoint i hi).trans (single_le_sum hp hi)
    have hA := outerMiss_nonneg R A i
    have hB := outerMiss_nonneg R B i
    unfold outerSize outerSmall at he
    have hm : outerMiss R A i = 0 ∧ outerMiss R B i = 0 := by
      rcases le_total (outerMiss R A i) (outerMiss R B i) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
        omega
    rcases mem_union.mp hv with hv'|hv'
    · exact short_full hm.1 hv'
    · exact short_full hm.2 hv'
  refine ⟨hfull, fun i hi j hj he => ?_⟩
  have hle := (single_le_sum (hf i hi) hj).trans (single_le_sum hrow hi)
  have hd : outerDiff R (A ∪ B) i j = 0 := by
    refine sum_eq_zero fun v hv => ?_
    simp [Fdf.bit, hfull i hi v hv, hfull j hj v hv]
  rw [outerPair, ite_eq_left he, hd] at hle
  omega

open scoped Classical in
theorem shiftedExterior_strict {R : V → V → Prop} (hr : symm0 R)
    (A B C : Finset V) (t α β : ℤ) (ht : 0 < t) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hα : 0 ≤ α) (hab : α ≤ β) (hR : 1 ≤ α + β) (hC : (C.card : ℤ) = t + 4 - (α + β))
    (hpos : ∀ i ∈ C, 1 ≤ outerDelta R A B t i)
    (hext : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ i ∈ U, 2 * outerDelta R A B t i)+
        ∑ i ∈ U, ∑ j ∈ U, outerBias R (outerType R A B) i j) :
    0 ≤ shiftedExterior6 R A B C t α β ∧
      (shiftedExterior6 R A B C t α β ≤ 0 →
        (∀ i ∈ C, ∀ v ∈ A ∪ B, R i v) ∧ (∀ i ∈ C, ∀ j ∈ C, ¬R i j)) := by
  by_cases hplus : 0 < shiftedExterior6 R A B C t α β
  · exact ⟨hplus.le, fun h => False.elim (hplus.not_ge h)⟩
  have hle : shiftedExterior6 R A B C t α β ≤ 0 := le_of_not_gt hplus
  apply pure_nonneg A B C t α β ht ha hb hR hpos
  by_cases hsmall : α + β = 1 ∧ t ≤ 3
  · have h0 : α = 0 := by omega
    have h1 : β = 1 := by omega
    subst α β
    have hind := ((shiftedExterior_tiny hr A B C t ht hsmall.2 hd
      (by omega) hb (by omega) hpos).resolve_left hplus).2
    intro i hi j hj
    rw [outerPair, ite_eq_right (hind i hi j hj)]
    exact sum_nonneg fun _ _ => Fdf.bit_nonneg _
  let q := max 1 ((C.card : ℤ) - 1)
  have hq : 0 < q := by unfold q; omega
  have hqC : (C.card : ℤ) - 1 ≤ q := le_max_right _ _
  have hq2 : q < 2 * t ∨ (t = 1 ∧ α + β = 2) := by unfold q; omega
  have hshape : shiftedShape t α β q := by unfold shiftedShape q; omega
  obtain ⟨hpoint, hpair⟩ := (shifted_short_flow hr A B C t α β q ht hα (by omega)
    hd ha hb hq hqC hshape (fun _ => hpos) hext).2 hle
  have htight (i : V) (hi : i ∈ C) (j : V) (hj : j ∈ C) (he : R i j) :=
    hpair i hi j hj he hR (hpos i hi) (hpos j hj)
  have hu := tight_small_zero hr A B C t α β q hd ha hb hα hab hq hqC hq2 hpos hpoint htight
  intro i hi j hj
  by_cases he : R i j
  · have hsame : outerType R A B i ↔ outerType R A B j := by
      by_contra hn
      have hp := ((htight i hi j hj he).2 hn).1
      rw [hu i hi, hu j hj] at hp
      omega
    have hh := short_same_lower hd t α β ha hb i j he hsame
    rw [hu i hi, hu j hj, add_zero, add_zero] at hh
    exact (add_nonneg (by split <;> omega) (abs_nonneg _)).trans hh
  · rw [outerPair, ite_eq_right he]
    exact sum_nonneg fun _ _ => Fdf.bit_nonneg _

end FonDerFlaassV2
