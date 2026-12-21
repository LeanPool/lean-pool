/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.OuterFlow

/-!
# Paying a variable amount on each same-side edge

The integer scale L is a common denominator. A symmetric quantity K
supported on same - side edges is bounded pointwise by L and in each
row by L times the available missing - neighbor difference.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
private theorem rotated (S : Finset V) (f : V → V → V → ℤ) :
    outerTriple S (fun i j k => f j k i) = outerTriple S f := by
  unfold outerTriple
  calc
    _ = ∑ j ∈ S, ∑ i ∈ S, ∑ k ∈ S, f j k i := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

open scoped Classical in
private theorem switched (S : Finset V) (f : V → V → V → ℤ) :
    outerTriple S (fun i j k => f j i k) = outerTriple S f := by
  unfold outerTriple
  exact sum_comm

open scoped Classical in
private def paid (R : V → V → Prop) (P : V → Prop) (i j k : V) : ℤ :=
  bit ((P i ↔ P j) ∧ ¬(P i ↔ P k) ∧ R i j ∧ R i k ∧ R j k)

open scoped Classical in
private theorem paid_cycle {R : V → V → Prop} (h : symm0 R)
    (P : V → Prop) (i j k : V) :
    paid R P i j k + paid R P j k i + paid R P k i j ≤
      coreOddBit (R i j) (R i k) (R j k) := by
  have hab : R j i ↔ R i j := ⟨h.2 _ _, h.2 _ _⟩
  have hac : R k i ↔ R i k := ⟨h.2 _ _, h.2 _ _⟩
  have hbc : R k j ↔ R j k := ⟨h.2 _ _, h.2 _ _⟩
  by_cases ha : R i j
  · by_cases hb : R i k
    · by_cases hc : R j k
      · by_cases hi : P i <;> by_cases hj : P j <;> by_cases hk : P k <;>
          norm_num [paid, coreOddBit, Fdf.bit, hab, hac, hbc, ha, hb, hc, hi, hj, hk]
      · simp only [paid, Fdf.bit, hbc, hc, and_false, false_and, ite_false, add_zero]
        exact bit_nonneg _
    · simp only [paid, Fdf.bit, hac, hb, and_false, false_and, ite_false, add_zero]
      exact bit_nonneg _
  · simp only [paid, Fdf.bit, hab, ha, and_false, false_and, ite_false, add_zero]
    exact bit_nonneg _

open scoped Classical in
private theorem paid_total {R : V → V → Prop} (h : symm0 R)
    (P : V → Prop) (C : Finset V) :
    3 * outerTriple C (paid R P) ≤ coreOdd6 R C := by
  have hsum : outerTriple C (fun i j k =>
      paid R P i j k + paid R P j k i + paid R P k i j) ≤ coreOdd6 R C :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => paid_cycle h P i j k
  have h' : outerTriple C (fun i j k => paid R P k i j) = outerTriple C (paid R P) :=
    (rotated C (fun i j k => paid R P j k i)).trans (rotated C (paid R P))
  simp only [outerTriple, sum_add_distrib] at hsum
  change outerTriple C (paid R P) + outerTriple C (fun i j k => paid R P j k i) +
    outerTriple C (fun i j k => paid R P k i j) ≤ _ at hsum
  rw [rotated C (paid R P), h'] at hsum
  omega

open scoped Classical in
private def missingCharge (R : V → V → Prop) (P : V → Prop) (K : V → V → ℤ)
    (i j k : V) : ℤ := K i j * bit (outerCrossFree R P i k)

open scoped Classical in
private theorem charge_one {R : V → V → Prop} (P : V → Prop)
    (K : V → V → ℤ) (L : ℤ) (hL : 0 ≤ L)
    (i j k : V) (hn : 0 ≤ K i j) (hl : K i j ≤ L) (he : K i j = K j i)
    (hs : K i j ≠ 0 → (P i ↔ P j) ∧ R i j) :
    K i j * bit (¬(P i ↔ P k)) ≤
      L * paid R P i j k + missingCharge R P K i j k + missingCharge R P K j i k := by
  unfold missingCharge
  rw [← he]
  by_cases h0 : K i j = 0
  · simp only [h0, zero_mul, add_zero]; exact mul_nonneg hL (bit_nonneg _)
  obtain ⟨hp, hr⟩ := hs h0
  by_cases hok : P i ↔ P k
  · have h1 := mul_nonneg hL (bit_nonneg ((P i ↔ P j) ∧ ¬(P i ↔ P k) ∧ R i j ∧ R i k ∧ R j k))
    unfold paid
    rw [show bit (¬(P i ↔ P k)) = 0 by simp [Fdf.bit, hok], mul_zero]
    exact add_nonneg (add_nonneg h1 (mul_nonneg hn (bit_nonneg _))) (mul_nonneg hn (bit_nonneg _))
  have hjk : ¬(P j ↔ P k) := fun h => hok (hp.trans h)
  by_cases h1 : R i k <;> by_cases h2 : R j k <;>
    simp [Fdf.bit, paid, outerCrossFree, hp, hr, h1, h2, hjk] <;> omega

open scoped Classical in
theorem shifted_pay {R : V → V → Prop} (hr : symm0 R)
    (C : Finset V) (P : V → Prop) (x : V → ℤ) (K : V → V → ℤ)
    (L : ℤ) (hL : 0 ≤ L)
    (hl : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ K i j ∧ K i j ≤ L ∧ K i j = K j i ∧
      (K i j ≠ 0 → (P i ↔ P j) ∧ R i j))
    (hrow : ∀ i ∈ C, ∑ j ∈ C, K i j ≤ L * x i) :
    3 * (∑ i ∈ C, ∑ j ∈ C, K i j * outerOpp C P i) ≤
      L * coreOdd6 R C + 3 * L * (∑ i ∈ C, ∑ j ∈ C, bit (outerCrossFree R P i j) * (x i
        + x j)) := by
  let F := missingCharge R P K
  have hsum : (∑ i ∈ C, ∑ j ∈ C, K i j * outerOpp C P i) ≤
      L * outerTriple C (paid R P) + outerTriple C F +
        outerTriple C (fun i j k => F j i k) := by
    unfold outerTriple outerOpp
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k _ => ?_
    obtain ⟨hn, hu, he, hs⟩ := hl i hi j hj
    exact charge_one P K L hL i j k hn hu he hs
  rw [switched C F] at hsum
  have hcross : outerTriple C F ≤ L * (∑ i ∈ C, ∑ k ∈ C, bit (outerCrossFree R P i k) * x i) := by
    unfold outerTriple
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun k _ => ?_
    unfold F missingCharge
    rw [← sum_mul]
    have hu := mul_le_mul_of_nonneg_right (hrow i hi) (bit_nonneg (outerCrossFree R P i k))
    linarith only [hu]
  have hcomm : (∑ i ∈ C, ∑ j ∈ C, bit (outerCrossFree R P i j) * x j) =
      ∑ i ∈ C, ∑ j ∈ C, bit (outerCrossFree R P i j) * x i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : outerCrossFree R P j i ↔ outerCrossFree R P i j := by
      unfold outerCrossFree
      rw [show R j i = R i j from propext ⟨hr.2 _ _, hr.2 _ _⟩, iff_comm (a:=P j)]
    rw [propext h]
  simp only [mul_add, sum_add_distrib, hcomm]
  linarith only [hsum, hcross, mul_le_mul_of_nonneg_left (paid_total hr P C) hL]

open scoped Classical in
/-- An integral form of the exterior payment estimate. The function B
allocates point surplus to pairs. Its row sum is charged only once. -/
theorem shifted_flow_tight {R : V → V → Prop} (hr : symm0 R)
    (C : Finset V) (P : V → Prop) (x c W point : V → ℤ)
    (K B pair : V → V → ℤ) (L D : ℤ) (hL : 0 < L) (hD : 0 < D)
    (hw : ∀ i ∈ C, 0 ≤ W i ∧ W i ≤ D)
    (hl : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ K i j ∧ K i j ≤ L ∧ K i j = K j i ∧
      (K i j ≠ 0 → (P i ↔ P j) ∧ R i j))
    (hrow : ∀ i ∈ C, ∑ j ∈ C, K i j ≤ L * x i)
    (hpoint : ∀ i ∈ C, L * (W i * (2 * c i)) + 4 * (∑ j ∈ C, B i j) ≤ 4 * L * point i)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, L * (W i * W j * outerBias R P i j) ≤
      2 * D * (L * pair i j + B i j + B j i + K i j * outerOpp C P i -
        L * (bit (outerCrossFree R P i j) * (x i + x j))))
    (hext : ∀ U : Finset V, U ⊆ C →
        0 ≤ (∑ i ∈ U, 2 * c i) + ∑ i ∈ U, ∑ j ∈ U, outerBias R P i j) :
    0 ≤ 6 * (∑ i ∈ C, point i) + 3 * (∑ i ∈ C, ∑ j ∈ C, pair i j) + coreOdd6 R C ∧
    ((6 * (∑ i ∈ C, point i) + 3 * (∑ i ∈ C, ∑ j ∈ C, pair i j) + coreOdd6 R C ≤ 0) →
    (∀ i ∈ C, L * (W i * (2 * c i)) + 4 * (∑ j ∈ C, B i j) = 4 * L * point i) ∧
    (∀ i ∈ C, ∀ j ∈ C, L * (W i * W j * outerBias R P i j) =
      2 * D * (L * pair i j + B i j + B j i + K i j * outerOpp C P i -
        L * (bit (outerCrossFree R P i j) * (x i + x j))))) := by
  have hp := sum_le_sum hpoint
  have hq := sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
  have hb := shifted_pay hr C P x K L hL.le hl hrow
  have hd (i : V) : outerBias R P i i = 0 := by simp [outerBias, Fdf.bit, hr.1 i]
  have hweight := outerWeighted_nonneg C D hD (fun i => 2 * c i) (outerBias R P) hd hext W hw
  have hcomm : (∑ i ∈ C, ∑ j ∈ C, B j i) = ∑ i ∈ C, ∑ j ∈ C, B i j := sum_comm
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hp hq
  rw [hcomm] at hq
  unfold outerWeighted at hweight
  have hpos := mul_nonneg hD.le (sub_nonneg.mpr hp)
  have hbudget := mul_nonneg hD.le (sub_nonneg.mpr hb)
  have hweighted := mul_nonneg hL.le hweight
  constructor
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * D * L by positivity)
    linarith only [hpos, hbudget, hweighted, hq]
  intro he
  have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * D * L by positivity) he
  constructor
  · apply (sum_eq_sum_iff_of_le hpoint).mp
    simp only [sum_add_distrib, ←mul_sum]
    apply le_antisymm hp
    apply le_of_mul_le_mul_left _ hD
    linarith only [hbudget, hweighted, hq, hz]
  · have hsum := fun i hi => sum_le_sum (hpair i hi)
    have hiff := (sum_eq_sum_iff_of_le hsum)
    have ht := hiff.mp (by
      simp only [sum_add_distrib, sum_sub_distrib, ←mul_sum]
      rw [hcomm]
      apply le_antisymm hq
      linarith only [hpos, hbudget, hweighted, hz])
    exact fun i hi => (sum_eq_sum_iff_of_le (hpair i hi)).mp (ht i hi)

open scoped Classical in
theorem shifted_flow {R : V → V → Prop} (hr : symm0 R)
    (C : Finset V) (P : V → Prop) (x c W point : V → ℤ)
    (K B pair : V → V → ℤ) (L D : ℤ) (hL : 0 < L) (hD : 0 < D)
    (hw : ∀ i ∈ C, 0 ≤ W i ∧ W i ≤ D)
    (hl : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ K i j ∧ K i j ≤ L ∧ K i j = K j i ∧
      (K i j ≠ 0 → (P i ↔ P j) ∧ R i j))
    (hrow : ∀ i ∈ C, ∑ j ∈ C, K i j ≤ L * x i)
    (hpoint : ∀ i ∈ C, L * (W i * (2 * c i)) + 4 * (∑ j ∈ C, B i j) ≤ 4 * L * point i)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, L * (W i * W j * outerBias R P i j) ≤
      2 * D * (L * pair i j + B i j + B j i + K i j * outerOpp C P i -
        L * (bit (outerCrossFree R P i j) * (x i + x j))))
    (hext : ∀ U : Finset V, U ⊆ C →
        0 ≤ (∑ i ∈ U, 2 * c i) + ∑ i ∈ U, ∑ j ∈ U, outerBias R P i j) :
    0 ≤ 6 * (∑ i ∈ C, point i) + 3 * (∑ i ∈ C, ∑ j ∈ C, pair i j) + coreOdd6 R C := by
  exact (shifted_flow_tight hr C P x c W point K B pair L D hL hD hw hl hrow hpoint hpair hext).1

end FonDerFlaassV2
