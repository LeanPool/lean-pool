/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreOuterCompat
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterGuard

/-! # Core Outer Bridge -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
theorem coreOuterToH6 (R : V → V → Prop) {A B C : Finset V}
    (hc : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (h : outerU3 (coreFix R A B) (A ∪ B ∪ C) n ≤
      3 * r * α * β - 6 * r * (∑ z ∈ C, outerSmall (coreFix R A B) A B z)) :
    coreH6 (coreFix R A B) (A ∪ B ∪ C) n + 12 * r * coreMinMissSum R A B C ≤ 6 * (r * α * β) :=
  coreOuterToH6_raw R hc n r α β (by simpa only [outerSmall] using h)

open scoped Classical in
theorem coreFix_outerType_on (R : V → V → Prop) {A B : Finset V}
    {z : V} (hz : z ∉ A ∪ B) :
    outerType (coreFix R A B) A B z = outerType R A B z := by
  unfold outerType outerMiss
  rw [coreFix_deg_on R A hz, coreFix_deg_on R B hz]

open scoped Classical in
theorem coreFix_outerDelta_on (R : V → V → Prop) {A B : Finset V}
    {z : V} (hz : z ∉ A ∪ B) (n : ℤ) :
    outerDelta (coreFix R A B) A B n z = outerDelta R A B n z := by
  unfold outerDelta
  rw [coreFix_outerType_on R hz, coreFix_deg_on R A hz, coreFix_deg_on R B hz]

open scoped Classical in
theorem coreFix_outerBias_on (R : V → V → Prop) {A B : Finset V}
    {z w : V} (hz : z ∉ A ∪ B) (hw : w ∉ A ∪ B) :
    outerBias (coreFix R A B) (outerType (coreFix R A B) A B) z w =
      outerBias R (outerType R A B) z w := by
  unfold outerBias
  rw [coreFix_outerType_on R hz, coreFix_outerType_on R hw, coreFix_out_left R hz]

open scoped Classical in
theorem coreOuterOfExpansion {R : V → V → Prop} (hR : symm0 R)
    {A B C : Finset V} (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β : ℤ) (hn : 0 < n) (hr : r = α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β) (hc : (C.card : ℤ) = n - r)
    (hU : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ z ∈ U, 2 * outerDelta R A B n z) +
        ∑ z ∈ U, ∑ w ∈ U, outerBias R (outerType R A B) z w) :
    coreH6 (coreFix R A B) (A ∪ B ∪ C) n + 12 * r * coreMinMissSum R A B C ≤ 6 * (r * α * β) := by
  apply coreOuterToH6 R hUC n r α β
  apply outer_guard A B C n α β r hn (coreFix_symm0 hR A B hAB)
    hAB hUC ha hb hc hr hα hβ (coreFix_outerPerfectAB R hAB)
  intro U h
  have hnot (z : V) (hz : z ∈ U) : z ∉ A ∪ B := fun hu => disjoint_left.mp hUC hu (h hz)
  have h1 : (∑ z ∈ U, 2 * outerDelta (coreFix R A B) A B n z) =
      ∑ z ∈ U, 2 * outerDelta R A B n z := by
    exact sum_congr rfl fun z hz => by rw [coreFix_outerDelta_on R (hnot z hz) n]
  have h2 : (∑ z ∈ U, ∑ w ∈ U,
      outerBias (coreFix R A B) (outerType (coreFix R A B) A B) z w) =
      ∑ z ∈ U, ∑ w ∈ U, outerBias R (outerType R A B) z w := by
    exact sum_congr rfl fun z hz => sum_congr rfl fun w hw =>
      coreFix_outerBias_on R (hnot z hz) (hnot w hw)
  rw [h1, h2]
  exact hU U h

open scoped Classical in
private theorem coreBlock_sizes {A B C : Finset V} (hAB : Disjoint A B)
    (hUC : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hc : (C.card : ℤ) = n - r) (hr : r = α + β) :
    (((A ∪ B) ∪ C).card : ℤ) = 3 * n ∧ r = ((A ∪ B).card : ℤ) - 2 * n ∧ r ≤ n := by
  have hU : ((A ∪ B).card : ℤ) = 2 * n + r := by
    rw [card_union_of_disjoint hAB, Nat.cast_add, ha, hb, hr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hUC, Nat.cast_add, hU, hc]
    ring
  · rw [hU]
    ring
  · linarith only [Int.natCast_nonneg C.card, hc]

open scoped Classical in
theorem coreFull_total {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β D : ℤ) (hn : 0 < n) (hr : r = α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β) (hc : (C.card : ℤ) = n - r)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ r)
    (hD : 0 < D) (hDr : err G A B ≤ D * (r - D))
    (hcapD : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ D)
    (hU : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ z ∈ U, 2 * outerDelta (adj G) A B n z) +
        ∑ z ∈ U, ∑ w ∈ U, outerBias (adj G) (outerType (adj G) A B) z w) :
    h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B) ≤
      3 * (r * α * β - r * err G A B - 2 * r * miss G A B) := by
  obtain ⟨hS, hr', hrn⟩ := coreBlock_sizes hAB hUC n r α β ha hb hc hr
  have hO := coreOuterOfExpansion (adj_symm0 ho) hAB hUC n r α β hn hr hα hβ ha hb hc hU
  exact coreCombined_total ho hAB hUC n r α β hS hr' hrn hcap hO
    (corePhi_total ho hAB D r hD hDr hcapD)

open scoped Classical in
theorem coreFull_sides {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n r α β DA DB : ℤ) (hn : 0 < n) (hr : r = α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β) (hc : (C.card : ℤ) = n - r)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ r)
    (hcapA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA)
    (hcapB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB)
    (hU : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ z ∈ U, 2 * outerDelta (adj G) A B n z) +
        ∑ z ∈ U, ∑ w ∈ U, outerBias (adj G) (outerType (adj G) A B) z w) :
    2 * (h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B)) ≤
      6 * (r * α * β - 2 * r * err G A B - 2 * r * miss G A B + 2 * (DA + DB) * miss G A B)+
        3 * (phi2 (adj G) A + phi2 (adj G) B) := by
  obtain ⟨hS, hr', hrn⟩ := coreBlock_sizes hAB hUC n r α β ha hb hc hr
  have hO := coreOuterOfExpansion (adj_symm0 ho) hAB hUC n r α β hn hr hα hβ ha hb hc hU
  exact coreCombined_sides ho hAB hUC n r α β DA DB hS hr' hrn hcap hcapA hcapB hO

end Fdf
