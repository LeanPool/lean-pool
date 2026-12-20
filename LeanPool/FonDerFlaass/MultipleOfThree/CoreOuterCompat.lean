/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreCombine
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterExpand

/-! # Core Outer Compat -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
theorem coreFix_outerPerfectAB (R : V → V → Prop) {A B : Finset V}
    (hd : Disjoint A B) : outerPerfectAB (coreFix R A B) A B :=
  coreFix_perfect R hd

open scoped Classical in
theorem coreOuterMiss_eq (R : V → V → Prop) (A : Finset V) (z : V) :
    outerMiss R A z = deg (fun u v => ¬R u v) A z := by
  have hb (u : V) : bit (¬R z u) = 1 - bit (R z u) := by
    by_cases h : R z u <;> simp [bit, h]
  simp [outerMiss, deg, hb, sum_sub_distrib]

open scoped Classical in
theorem coreFix_outerSmall_sum (R : V → V → Prop) {A B C : Finset V}
    (hc : Disjoint (A ∪ B) C) :
    (∑ z ∈ C, min (outerMiss (coreFix R A B) A z) (outerMiss (coreFix R A B) B z)) =
      coreMinMissSum R A B C := by
  unfold coreMinMissSum
  apply sum_congr rfl
  intro z hz
  have h : z ∉ A ∪ B := fun hu => disjoint_left.mp hc hu hz
  rw [coreOuterMiss_eq, coreOuterMiss_eq, coreFix_miss_deg R A h, coreFix_miss_deg R B h]

open scoped Classical in
theorem coreOuterToH6_raw (R : V → V → Prop) {A B C : Finset V}
    (hc : Disjoint (A ∪ B) C) (n r α β : ℤ)
    (h : outerU3 (coreFix R A B) (A ∪ B ∪ C) n ≤
      3 * r * α * β - 6 * r * (∑ z ∈ C, min (outerMiss (coreFix R A B) A z) (outerMiss
        (coreFix R A B) B z))) :
    coreH6 (coreFix R A B) (A ∪ B ∪ C) n + 12 * r * coreMinMissSum R A B C ≤ 6 * (r * α * β) := by
  rw [coreFix_outerSmall_sum R hc] at h
  unfold outerU3 at h
  unfold coreH6
  linarith only [h]

open scoped Classical in
theorem coreFix_deg_on (R : V → V → Prop) {A B : Finset V} (X : Finset V)
    {z : V} (hz : z ∉ A ∪ B) :
    deg (coreFix R A B) X z = deg R X z := by
  unfold deg
  exact sum_congr rfl fun v _ => by rw [coreFix_out_left R hz]

end Fdf
