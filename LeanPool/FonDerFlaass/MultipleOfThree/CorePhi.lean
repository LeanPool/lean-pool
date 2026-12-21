/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Core Phi -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
private theorem core_bit_symm {R : V → V → Prop} (hs : symm0 R) (u v : V) :
    bit (R u v) = bit (R v u) := by
  congr 1
  exact propext ⟨hs.2 u v, hs.2 v u⟩

open scoped Classical in
private theorem core_sum_neighbor {R : V → V → Prop} (hs : symm0 R)
    (S : Finset V) (u : V) :
    2 * (∑ v ∈ S, bit (R u v) * deg R S v) ≤ arcs R S +
      (∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R u w) * bit (R v w)) := by
  have hbit (v w : V) :
      bit (R u v) * bit (R v w) + bit (R u w) * bit (R v w) ≤
        bit (R v w) + bit (R u v) * bit (R u w) * bit (R v w) := by
    by_cases huv : R u v <;> by_cases huw : R u w <;> by_cases hvw : R v w <;>
      simp [bit, huv, huw, hvw]
  have h :
      (∑ v ∈ S, ∑ w ∈ S,
        (bit (R u v) * bit (R v w) + bit (R u w) * bit (R v w))) ≤
      (∑ v ∈ S, ∑ w ∈ S,
        (bit (R v w) + bit (R u v) * bit (R u w) * bit (R v w))) :=
    sum_le_sum fun v _ => sum_le_sum fun w _ => hbit v w
  have hL :
      (∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R v w)) =
        (∑ v ∈ S, bit (R u v) * deg R S v) := by
    simp only [deg, mul_sum]
  have hL' :
      (∑ v ∈ S, ∑ w ∈ S, bit (R u w) * bit (R v w)) =
        (∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R v w)) := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
      rw [core_bit_symm hs w v]
  simp only [sum_add_distrib] at h
  rw [hL', hL] at h
  change _ + _ ≤ arcs R S + _ at h
  linarith only [h]

open scoped Classical in
theorem core_phi2_le {R : V → V → Prop} (S : Finset V) (D e : ℤ)
    (hs : symm0 R) (ha : arcs R S = 2 * e) (hD : 0 < D)
    (hd : ∀ v ∈ S, deg R S v ≤ D) :
    D * phi2 R S ≤ 2 * (D ^ 2 * e + e ^ 2) := by
  let W : ℤ := ∑ u ∈ S, ∑ v ∈ S, bit (R u v) * deg R S u * deg R S v
  let T (u : V) : ℤ := ∑ v ∈ S, ∑ w ∈ S,
    bit (R u v) * bit (R u w) * bit (R v w)
  have hT (u : V) : 0 ≤ T u := by
    exact sum_nonneg fun v _ => sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have hTsum : (∑ u ∈ S, T u) = tri6 R S := rfl
  have hWsum :
      (∑ u ∈ S, deg R S u * (∑ v ∈ S, bit (R u v) * deg R S v)) = W := by
    unfold W
    simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hw0 :
      (∑ u ∈ S, 2 * (deg R S u * (∑ v ∈ S, bit (R u v) * deg R S v))) ≤
      (∑ u ∈ S, (deg R S u * arcs R S + D * T u)) := by
    apply sum_le_sum
    intro u hu
    calc
      _ = deg R S u * (2 * (∑ v ∈ S, bit (R u v) * deg R S v)) := by ring
      _ ≤ deg R S u * (arcs R S + T u) :=
        mul_le_mul_of_nonneg_left (core_sum_neighbor hs S u) (deg_nonneg _ _ _)
      _ = deg R S u * arcs R S + deg R S u * T u := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hd u hu) (hT u))
  have hw1 : 2 * W ≤ 4 * e ^ 2 + D * tri6 R S := by
    rw [← mul_sum, hWsum, sum_add_distrib, ← sum_mul, ← mul_sum, hTsum] at hw0
    change 2 * W ≤ arcs R S * arcs R S + D * tri6 R S at hw0
    rw [ha] at hw0
    linarith only [show 2 * W ≤ (2 * e) * (2 * e) + D * tri6 R S from hw0,
      show (2 * e) * (2 * e) = 4 * e ^ 2 by ring]
  have hp (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
      bit (R u v) * (D * deg R S u + D * deg R S v) ≤
        bit (R u v) * D ^ 2 + bit (R u v) * deg R S u * deg R S v := by
    have h := mul_nonneg (sub_nonneg.mpr (hd u hu)) (sub_nonneg.mpr (hd v hv))
    have h' : D * deg R S u + D * deg R S v ≤ D ^ 2 + deg R S u * deg R S v := by
      nlinarith only [h]
    have h'' := mul_le_mul_of_nonneg_left h' (bit_nonneg (R u v))
    nlinarith only [h'']
  have hp0 :
      (∑ u ∈ S, ∑ v ∈ S, bit (R u v) * (D * deg R S u + D * deg R S v)) ≤
      (∑ u ∈ S, ∑ v ∈ S,
        (bit (R u v) * D ^ 2 + bit (R u v) * deg R S u * deg R S v)) :=
    sum_le_sum fun u hu => sum_le_sum fun v hv => hp u v hu hv
  have hA :
      (∑ u ∈ S, ∑ v ∈ S, bit (R u v) * (D * deg R S u)) = D * squares R S := by
    unfold squares
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by
      rw [← sum_mul]
      change deg R S u * (D * deg R S u) = _
      ring
  have hB :
      (∑ u ∈ S, ∑ v ∈ S, bit (R u v) * (D * deg R S v)) =
      (∑ u ∈ S, ∑ v ∈ S, bit (R u v) * (D * deg R S u)) := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [core_bit_symm hs v u]
  have hE :
      (∑ u ∈ S, ∑ v ∈ S, bit (R u v) * D ^ 2) = 2 * (D ^ 2 * e) := by
    simp only [← sum_mul]
    change arcs R S * D ^ 2 = _
    rw [ha]
    ring
  simp only [mul_add, sum_add_distrib] at hp0
  rw [hB, hA, hE] at hp0
  change _ ≤ _ + W at hp0
  have ht : 0 ≤ D * tri6 R S := by
    rw [← hTsum]
    exact mul_nonneg hD.le (sum_nonneg fun u _ => hT u)
  unfold phi2
  nlinarith only [hw1, hp0, ht]

end Fdf
