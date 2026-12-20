/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreRepair
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreZ

/-! # Core Combine -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Sum over the exterior of the smaller missing degree into the two core parts. -/
def coreMinMissSum (R : V → V → Prop) (A B C : Finset V) : ℤ :=
  ∑ z ∈ C, min (deg (fun u v => ¬R u v) A z) (deg (fun u v => ¬R u v) B z)

open scoped Classical in
theorem coreFix_perfect (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B) :
    (∀ u ∈ A, ∀ v ∈ A, ¬coreFix R A B u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬coreFix R A B u v) ∧
      (∀ u ∈ A, ∀ v ∈ B, coreFix R A B u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    rw [coreFix_ii R (mem_union_left B hu) (mem_union_left B hv)]
    intro h
    rcases h with h | h
    · exact disjoint_left.mp hd hv h.2
    · exact disjoint_left.mp hd hu h.1
  · intro u hu v hv
    rw [coreFix_ii R (mem_union_right A hu) (mem_union_right A hv)]
    intro h
    rcases h with h | h
    · exact disjoint_left.mp hd h.1 hu
    · exact disjoint_left.mp hd h.2 hv
  · intro u hu v hv
    exact (coreFix_ii R (mem_union_left B hu) (mem_union_right A hv)).mpr
      (Or.inl ⟨hu, hv⟩)

open scoped Classical in
theorem coreFix_miss_deg (R : V → V → Prop) {A B : Finset V} (X : Finset V)
    {z : V} (hz : z ∉ A ∪ B) :
    deg (fun u v => ¬coreFix R A B u v) X z = deg (fun u v => ¬R u v) X z := by
  unfold deg
  exact sum_congr rfl fun v _ => by
    change bit (¬coreFix R A B z v) = bit (¬R z v)
    rw [coreFix_out_left R hz]

open scoped Classical in
theorem coreFix_minMissSum (R : V → V → Prop) {A B C : Finset V}
    (hc : Disjoint (A ∪ B) C) :
    coreMinMissSum (coreFix R A B) A B C = coreMinMissSum R A B C := by
  unfold coreMinMissSum
  apply sum_congr rfl
  intro z hz
  have h : z ∉ A ∪ B := fun hu => disjoint_left.mp hc hu hz
  rw [coreFix_miss_deg R A h, coreFix_miss_deg R B h]

open scoped Classical in
private theorem core_min_twice (a b : ℤ) : min (2 * a) (2 * b) = 2 * min a b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (show 2 * a ≤ 2 * b by linarith)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (show 2 * b ≤ 2 * a by linarith)]

open scoped Classical in
theorem coreCombinedZ {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (hS : (((A ∪ B) ∪ C).card : ℤ) = 3 * n)
    (hr : r = ((A ∪ B).card : ℤ) - 2 * n)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ r)
    (hOuter : coreH6 (coreFix (adj G) A B) (A ∪ B ∪ C) n +
      12 * r * coreMinMissSum (adj G) A B C ≤ 6 * (r * α * β)) :
    2 * (h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B)) ≤
      6 * (r * α * β - 2 * r * err G A B - 2 * n * miss G A B) +
        (6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B)) := by
  have hcap' : ∀ u ∈ A ∪ B, deg (coreJ (adj G) A B) (A ∪ B) u ≤ r := by
    rw [coreJ_adj G A B]
    exact hcap
  have h := coreRepair_sharp (adj_symm0 ho) hd hc n r hS hr hcap'
  change _ ≥ _ - 12 * r * coreMinMissSum (adj G) A B C at h
  rw [coreH6_adj ho, coreJ_adj G A B, coreJ_arcs_adj ho hd,
    core_adj_arcs ho A, core_adj_arcs ho B, core_min_twice] at h
  have hC : (C.card : ℤ) = n - r := by
    rw [card_union_of_disjoint hc, Nat.cast_add] at hS
    linarith only [hS, hr]
  rw [hC, show coreMiss (adj G) A B = miss G A B from rfl] at h
  nlinarith only [h, hOuter]

open scoped Classical in
theorem coreCombined_total {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (hS : (((A ∪ B) ∪ C).card : ℤ) = 3 * n)
    (hr : r = ((A ∪ B).card : ℤ) - 2 * n) (hrn : r ≤ n)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ r)
    (hOuter : coreH6 (coreFix (adj G) A B) (A ∪ B ∪ C) n +
      12 * r * coreMinMissSum (adj G) A B C ≤ 6 * (r * α * β))
    (hφ : phi2 (jj G A B) (A ∪ B) ≤ 2 * r * err G A B) :
    h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B) ≤
      3 * (r * α * β - r * err G A B - 2 * r * miss G A B) := by
  have h := coreCombinedZ ho hd hc n r α β hS hr hcap hOuter
  have hm := mul_le_mul_of_nonneg_right hrn (miss_nonneg G A B)
  unfold phi2 at hφ
  nlinarith only [h, hm, hφ, core_tri6_nonneg (jj G A B) (A ∪ B)]

open scoped Classical in
theorem coreCombined_sides {G : V → V → Prop} (ho : oriented G) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (n r α β DA DB : ℤ)
    (hS : (((A ∪ B) ∪ C).card : ℤ) = 3 * n)
    (hr : r = ((A ∪ B).card : ℤ) - 2 * n) (hrn : r ≤ n)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ r)
    (hcapA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ DA)
    (hcapB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ DB)
    (hOuter : coreH6 (coreFix (adj G) A B) (A ∪ B ∪ C) n +
      12 * r * coreMinMissSum (adj G) A B C ≤ 6 * (r * α * β)) :
    2 * (h3 G (A ∪ B ∪ C) n + 6 * (n - r) * min (arcs G A) (arcs G B)) ≤
      6 * (r * α * β - 2 * r * err G A B - 2 * r * miss G A B + 2 * (DA + DB) * miss G A B) +
        3 * (phi2 (adj G) A + phi2 (adj G) B) := by
  have h := coreCombinedZ ho hd hc n r α β hS hr hcap hOuter
  have hz := coreZ_sides ho hd DA DB hcapA hcapB
  have hm := mul_le_mul_of_nonneg_right hrn (miss_nonneg G A B)
  nlinarith only [h, hz, hm, miss_nonneg G A B]

end Fdf
