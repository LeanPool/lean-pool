/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.OuterCompress
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterFlow

/-! # Outer Guard -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The threshold `n` plus the degree difference ordered by the exterior type. -/
def outerDelta (R : V → V → Prop) (A B : Finset V) (n : ℤ) (z : V) : ℤ :=
  if outerType R A B z then deg R A z - deg R B z + n
  else deg R B z - deg R A z + n

open scoped Classical in
private theorem outerDelta_true (R : V → V → Prop) (A B : Finset V)
    (n β : ℤ) (z : V) (hb : (B.card : ℤ) = n + β) (h : outerType R A B z) :
    outerDelta R A B n z = (A.card : ℤ) - outerSize R A B z - β := by
  have hp : 0 ≤ outerMiss R A z - outerMiss R B z := sub_nonneg.mpr h
  simp only [outerDelta, ite_eq_left h, outerSize, abs_of_nonneg hp]
  unfold outerMiss
  omega

open scoped Classical in
private theorem outerDelta_false (R : V → V → Prop) (A B : Finset V)
    (n α : ℤ) (z : V) (ha : (A.card : ℤ) = n + α) (h : ¬ outerType R A B z) :
    outerDelta R A B n z = (B.card : ℤ) - outerSize R A B z - α := by
  have hp : outerMiss R A z - outerMiss R B z ≤ 0 := by unfold outerType at h; omega
  simp only [outerDelta, ite_eq_right h, outerSize, abs_of_nonpos hp]
  unfold outerMiss
  omega

open scoped Classical in
private theorem outerOpp_count (C : Finset V) (P : V → Prop) (z : V) :
    ((C.filter (fun v => P z ↔ P v)).card : ℤ) + outerOpp C P z = C.card := by
  have h : ((C.filter (fun v => P z ↔ P v)).card : ℤ) =
      ∑ v ∈ C, bit (P z ↔ P v) := by
    calc
      _ = ∑ _v ∈ C.filter (fun v => P z ↔ P v), (1 : ℤ) := by simp
      _ = _ := by
        rw [Finset.sum_filter]
        exact sum_congr rfl fun x _ => by by_cases h : P z ↔ P x <;> simp [bit, h]
  rw [h, outerOpp, ← sum_add_distrib]
  have hx : (∑ v ∈ C, (bit (P z ↔ P v) + bit (¬(P z ↔ P v)))) =
      ∑ _v ∈ C, (1 : ℤ) := by
    apply sum_congr rfl
    intro v _
    by_cases hp : P z ↔ P v <;> simp [bit, hp]
  rw [hx]
  simp

open scoped Classical in
private theorem outerOpp_same (C : Finset V) (P : V → Prop) {z w : V}
    (h : P z ↔ P w) : outerOpp C P z = outerOpp C P w := by
  unfold outerOpp
  apply sum_congr rfl
  intro v _
  have h1 : (¬ (P z ↔ P v)) ↔ ¬ (P w ↔ P v) :=
    ⟨fun hn he => hn (h.trans he), fun hn he => hn (h.symm.trans he)⟩
  rw [propext h1]

open scoped Classical in
theorem outer_guard {R : V → V → Prop} (A B C : Finset V)
    (n α β r : ℤ) (hn : 0 < n) (hR : symm0 R)
    (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hc : (C.card : ℤ) = n - r) (hr : r = α + β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : outerPerfectAB R A B)
    (hU : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ z ∈ U, 2 * outerDelta R A B n z) +
        ∑ z ∈ U, ∑ w ∈ U, outerBias R (outerType R A B) z w) :
    outerU3 R (A ∪ B ∪ C) n ≤ 3 * r * α * β - 6 * r * (∑ z ∈ C, outerSmall R A B z) := by
  classical
  obtain ⟨K, hK⟩ := outer_choose_missing R A B
  let P := outerType R A B
  let s := outerSize R A B
  let c := outerDelta R A B n
  let S := outerChosen C P c
  let f := fun u v => if R u v then n + r - outerDist (K u) (K v) else outerDist (K u) (K v)
  have hs (u : V) (hu : u ∈ C) : 0 ≤ s u := abs_nonneg _
  have hαr : α ≤ r := by omega
  have hβr : β ≤ r := by omega
  have hr0 : 0 ≤ r := by omega
  have hka (z : V) (hz : P z) : K z ⊆ A := by
    simpa [P, hz] using (hK z).2.1
  have hkb (z : V) (hz : ¬P z) : K z ⊆ B := by
    simpa [P, hz] using (hK z).2.1
  have hkc (z : V) : ((K z).card : ℤ) = s z := (hK z).2.2
  have hca (z : V) (hz : P z) : c z = (A.card : ℤ) - s z - β :=
    outerDelta_true R A B n β z hb hz
  have hcb (z : V) (hz : ¬P z) : c z = (B.card : ℤ) - s z - α :=
    outerDelta_false R A B n α z ha hz
  have hsc (z : V) : s z ≤ n + r := by
    have he := hkc z
    by_cases hz : P z
    · have hh := Finset.card_le_card (hka z hz)
      omega
    · have hh := Finset.card_le_card (hkb z hz)
      omega
  have hOppD (u v : V) (h : ¬(P u ↔ P v)) :
      outerDist (K u) (K v) = s u + s v := by
    have hk : Disjoint (K u) (K v) := by
      by_cases hu : P u
      · have hv : ¬P v := fun hv => h ⟨fun _ => hv, fun _ => hu⟩
        exact hAB.mono (hka u hu) (hkb v hv)
      · have hv : P v := by
          by_contra hv
          exact h ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
        exact hAB.symm.mono (hkb u hu) (hka v hv)
    rw [outerDist_eq, Finset.disjoint_iff_inter_eq_empty.mp hk, Finset.card_empty, hkc, hkc]
    ring
  have hSameD (u v : V) (h : P u ↔ P v) :
      outerDist (K u) (K v) ≤ s u + s v ∧
      outerDist (K u) (K v)≤
        2 * (if P u then (A.card : ℤ) else B.card) - s u - s v := by
    by_cases hu : P u
    · have hh := outerDist_limited A (K u) (K v) (hka u hu) (hka v (h.mp hu))
      simpa [hkc, hu] using hh
    · have hh := outerDist_limited B (K u) (K v) (hkb u hu) (hkb v (fun hv => hu (h.mpr hv)))
      simpa [hkc, hu] using hh
  have hc0 (u : V) (hu : u ∈ C) : 0 ≤ c u := by
    have hh := hU {u} (Finset.singleton_subset_iff.mpr hu)
    simp [outerBias, bit, hR.1 u] at hh
    change 0 ≤ c u
    omega
  have hsel (u : V) (hu : u ∈ C) (hS : S u) :
      ((C.filter (fun v => P u ↔ P v)).card : ℤ) ≤ s u := by
    change c u < outerOpp C P u at hS
    have hh := outerOpp_count C P u
    by_cases hpu : P u
    · have h1 := hca u hpu
      omega
    · have h1 := hcb u hpu
      omega
  have hFlow :
      0 ≤ 6 * (∑ u ∈ C, s u * c u) + 3 * (∑ u ∈ C, ∑ v ∈ C, f u v) + coreOdd6 R C := by
    apply outer_flow hR C P n r hn hr0 s c f hs (fun u _ => hsc u) _ hc0 hsel _ _ _ hU
    · intro u hu v hv h
      have eu := hkc u
      have ev := hkc v
      by_cases hpu : P u
      · have hpv : ¬P v := fun hv => h ⟨fun _ => hv, fun _ => hpu⟩
        have h1 := Finset.card_le_card (hka u hpu)
        have h2 := Finset.card_le_card (hkb v hpv)
        omega
      · have hpv : P v := by by_contra hnv; exact h ⟨fun h => (hpu h).elim, fun h => (hnv h).elim⟩
        have h1 := Finset.card_le_card (hkb u hpu)
        have h2 := Finset.card_le_card (hka v hpv)
        omega
    · intro u hu v hv h
      have hh := hSameD u v h
      have hnon : 0 ≤ outerDist (K u) (K v) := by unfold outerDist; omega
      by_cases hE : R u v
      · simp only [f, ite_eq_left hE]
        by_cases hpu : P u <;> simp only [hpu, ↓reduceIte] at hh <;> omega
      · simpa [f, hE] using hnon
    · intro u hu v hv h hE huS hvS
      have hh := hSameD u v h
      have hop := outerOpp_same C P h
      change c u < outerOpp C P u at huS
      change c v < outerOpp C P v at hvS
      simp only [f, ite_eq_left hE]
      have hnD : 0 ≤ 2 * (2 * n + r) := by omega
      by_cases hpu : P u
      · have hpv := h.mp hpu
        simp only [hpu, ↓reduceIte] at hh
        have hu0 := hca u hpu
        have hv0 := hca v hpv
        have h1 := outer_same_edge n r (A.card : ℤ) (s u) (s v)
          (outerDist (K u) (K v)) β (by omega) hh.1 hh.2
        have h2 := outer_same_hi n r (A.card : ℤ) (s u) (s v) β
          (outerOpp C P u) (by omega) hr0 (hs u hu) (hs v hv)
          (by omega) (by omega)
        exact h2.trans (mul_le_mul_of_nonneg_left (by omega) hnD)
      · have hpv : ¬P v := fun hv => hpu (h.mpr hv)
        simp only [hpu, ↓reduceIte] at hh
        have hu0 := hcb u hpu
        have hv0 := hcb v hpv
        have h1 := outer_same_edge n r (B.card : ℤ) (s u) (s v)
          (outerDist (K u) (K v)) α (by omega) hh.1 hh.2
        have h2 := outer_same_hi n r (B.card : ℤ) (s u) (s v) α
          (outerOpp C P u) (by omega) hr0 (hs u hu) (hs v hv)
          (by omega) (by omega)
        exact h2.trans (mul_le_mul_of_nonneg_left (by omega) hnD)
    · intro u hu v hv h
      by_cases hE : R u v <;> simp [f, hOppD u v h, hE]
      ring
  have hPoint (z : V) : outerPoint R A B n α β z =
      s z * c z + 2 * n * outerSmall R A B z := by
    by_cases hz : P z
    · have hh : outerMiss R B z ≤ outerMiss R A z := hz
      have hs' : s z = outerMiss R A z - outerMiss R B z := abs_of_nonneg (sub_nonneg.mpr hh)
      rw [hca z hz, ha, hs']
      exact outer_point_exact n α β _ _ hh
    · have hh : outerMiss R A z ≤ outerMiss R B z := by
        change ¬ (outerMiss R B z ≤ outerMiss R A z) at hz
        omega
      have hs' : s z = outerMiss R B z - outerMiss R A z := by
        dsimp [s, outerSize]
        rw [abs_of_nonpos (by omega)]
        ring
      rw [hcb z hz, hb, hs']
      have hh' := outer_point_exact n β α (outerMiss R B z) (outerMiss R A z) hh
      unfold outerPoint outerSmall
      rw [min_comm (outerMiss R A z)]
      rw [← hh']
      ring
  have hPointSum : (∑ z ∈ C, outerPoint R A B n α β z) =
      (∑ z ∈ C, s z * c z) + 2 * n * (∑ z ∈ C, outerSmall R A B z) := by
    simp only [hPoint, Finset.sum_add_distrib, ←Finset.mul_sum]
  have hComp (z w : V) : f z w ≤ outerPair R (A ∪ B) n r z w+
      2 * outerSmall R A B z + 2 * outerSmall R A B w := by
    have hb0 (u : V) :
        ((outerMissingSet R (A ∪ B) u).card : ℤ) - (K u).card = 2 * outerSmall R A B u := by
      rw [outerMissingSet_union_card R A B hAB, hkc]
      by_cases hu : P u
      · have hh : outerMiss R B u ≤ outerMiss R A u := hu
        simp [s, outerSize, outerSmall, min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr hh)]
        omega
      · have hh : outerMiss R A u ≤ outerMiss R B u := by
          change ¬ (outerMiss R B u ≤ outerMiss R A u) at hu
          omega
        simp [s, outerSize, outerSmall, min_eq_left hh, abs_of_nonpos (sub_nonpos.mpr hh)]
        omega
    have h := outerDist_comp _ _ _ _ (hK z).1 (hK w).1
    rw [← outerDiff_eq, hb0 z] at h
    have h1 : |outerDiff R (A ∪ B) z w - outerDist (K z) (K w)|≤
        2 * outerSmall R A B z + 2 * outerSmall R A B w := by linarith only [h, hb0 w]
    obtain ⟨h2, h3⟩ := abs_le.mp h1
    by_cases hE : R z w <;> simp [f, outerPair, hE] <;> omega
  have hCompSum := sum_le_sum fun z (_ : z ∈ C) => sum_le_sum fun w (_ : w ∈ C) => hComp z w
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hCompSum
  rw [hc] at hCompSum
  have he := outer_expand hR A B C hAB hUC n α β r ha hb hc hr hp
  rw [hPointSum] at he
  nlinarith only [he, hCompSum, hFlow]

end Fdf
