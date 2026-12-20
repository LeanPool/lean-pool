/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedCheck
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreZ

/-! # Integer bounds for the error graph and its two sides -/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {R : V → V → Prop} {S : Finset V} {u : V}

open scoped Classical in
theorem shifted_bit_symm (hs : symm0 R) (v w : V) : bit (R v w) = bit (R w v) := by
  rw [show R v w ↔ R w v from ⟨hs.2 v w, hs.2 w v⟩]

open scoped Classical in
theorem shifted_deg_erase (R : V → V → Prop) (hu : u ∈ S) (v : V) :
    deg R S v = bit (R v u) + deg R (S.erase u) v := by
  unfold deg
  exact (add_sum_erase _ _ hu).symm

open scoped Classical in
theorem shifted_arcs_erase (hs : symm0 R) (hu : u ∈ S) :
    arcs R S = 2 * deg R S u + arcs R (S.erase u) := by
  have h1 := shifted_deg_erase R hu u
  rw [show bit (R u u) = 0 by simp [bit, hs.1 u], zero_add] at h1
  have h2 : (∑ v ∈ S.erase u, deg R S v) =
      deg R (S.erase u) u + arcs R (S.erase u) := by
    unfold arcs
    change _ = (∑ v ∈ S.erase u, bit (R u v)) + _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [shifted_deg_erase R hu v, shifted_bit_symm hs v u]
  unfold arcs
  rw [← add_sum_erase S (deg R S) hu, h2]
  unfold arcs
  linarith only [h1]

open scoped Classical in
theorem shifted_degree_edges (hs : symm0 R) (hu : u ∈ S) :
    2 * deg R S u ≤ arcs R S := by
  rw [shifted_arcs_erase hs hu]
  exact le_add_of_nonneg_right (arcs_nonneg _ _)

open scoped Classical in
private theorem arcs_even (hs : symm0 R) (S : Finset V) : (2 : ℤ) ∣ arcs R S := by
  induction S using Finset.induction_on with
  | empty => simp [arcs]
  | @insert u S hu ih =>
    rw [shifted_arcs_erase hs (mem_insert_self u S), erase_insert hu]
    exact dvd_add (dvd_mul_right _ _) ih

open scoped Classical in
theorem shifted_tri6_even (hs : symm0 R) (S : Finset V) : (2 : ℤ) ∣ tri6 R S := by
  apply Finset.dvd_sum
  intro u _
  let T : V → V → Prop := fun v w => R u v ∧ R u w ∧ R v w
  have hT : symm0 T := by
    constructor
    · exact fun v h => hs.1 v h.2.2
    · exact fun v w h => ⟨h.2.1, h.1, hs.2 v w h.2.2⟩
  have heq : (∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R u w) * bit (R v w)) =
      arcs T S := by
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    by_cases h : R u v <;> by_cases h' : R u w <;> simp [T, bit, h, h']
  rw [heq]
  exact arcs_even hT S

open scoped Classical in
private theorem degree_pair (hs : symm0 R) (e : ℤ) (ha : arcs R S = 2 * e)
    {v w : V} (hv : v ∈ S) (hw : w ∈ S) (hvw : R v w) :
    deg R S v + deg R S w ≤ e + 1 := by
  have hne : w ≠ v := by
    rintro rfl
    exact hs.1 w hvw
  have h := shifted_degree_edges hs (show w ∈ S.erase v from mem_erase.mpr ⟨hne, hw⟩)
  have h' := shifted_deg_erase R hv w
  rw [show bit (R w v) = 1 by simp [bit, hs.2 v w hvw]] at h'
  have h'' := shifted_arcs_erase hs hv
  omega

open scoped Classical in
theorem shifted_squares_pairs (hs : symm0 R) (S : Finset V) (e : ℤ)
    (ha : arcs R S = 2 * e) : squares R S ≤ e * (e + 1) := by
  have h₁ : (∑ v ∈ S, ∑ w ∈ S, bit (R v w) * deg R S v) = squares R S := by
    simp only [← sum_mul, squares, pow_two, deg]
  have h₂ : (∑ v ∈ S, ∑ w ∈ S, bit (R v w) * deg R S w) = squares R S := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [shifted_bit_symm hs w v]
  have h₃ : (∑ v ∈ S, ∑ w ∈ S, (bit (R v w) * deg R S v + bit (R v w) * deg R S w)) ≤
      ∑ v ∈ S, ∑ w ∈ S, bit (R v w) * (e + 1) := by
    apply sum_le_sum
    intro v hv
    apply sum_le_sum
    intro w hw
    rw [← mul_add]
    by_cases h : R v w
    · exact mul_le_mul_of_nonneg_left (degree_pair hs e ha hv hw h) (bit_nonneg _)
    · simp [bit, h]
  simp only [sum_add_distrib, h₁, h₂] at h₃
  simp only [← sum_mul] at h₃
  change squares R S + squares R S ≤ arcs R S * (e + 1) at h₃
  rw [ha] at h₃
  nlinarith only [h₃]

open scoped Classical in
theorem shifted_phi2_le (S : Finset V) (x e : ℤ) (hs : symm0 R)
    (ha : arcs R S = 2 * e) (hx : 0 < x) (hd : ∀ u ∈ S, deg R S u ≤ x) :
    phi2 R S ≤ 2 * ShiftedFinite.phi x e := by
  have h₁ := shifted_squares_pairs hs S e ha
  have h₂ : squares R S ≤ 2 * x * e := by
    have h : squares R S ≤ x * arcs R S := by
      unfold squares arcs
      rw [mul_sum]
      exact sum_le_sum fun v hv => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hd v hv) (deg_nonneg _ _ _)
    rw [ha] at h
    nlinarith only [h]
  have h₃ := core_phi2_le S x e hs ha hx hd
  obtain ⟨f, hf⟩ : (2 : ℤ) ∣ phi2 R S :=
    dvd_sub (dvd_mul_right _ _) (shifted_tri6_even hs S)
  have h₄ : f - x * e ≤ e * e / x := by
    apply (Int.le_ediv_iff_mul_le hx).2
    rw [hf] at h₃
    nlinarith only [h₃]
  have h₅ : phi2 R S ≤ 2 * squares R S := sub_le_self _ (core_tri6_nonneg R S)
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 2)
  exact le_min (by omega) (le_min (by omega) (by omega))

open scoped Classical in
theorem shifted_z_le (S : Finset V) (x e : ℤ) (hs : symm0 R)
    (ha : arcs R S = 2 * e) (hx : 0 < x) (hd : ∀ u ∈ S, deg R S u ≤ x) :
    6 * squares R S - 4 * tri6 R S ≤ 6 * ShiftedFinite.phi x e := by
  have h := shifted_phi2_le S x e hs ha hx hd
  unfold phi2 at h
  linarith only [h, core_tri6_nonneg R S]

open scoped Classical in
/-- Integer error term in the shifted estimate. -/
def shiftedZ (R : V → V → Prop) (S : Finset V) : ℤ :=
  (6 * squares R S - 4 * tri6 R S) / 6

open scoped Classical in
theorem shiftedZ_le (S : Finset V) (x e : ℤ) (hs : symm0 R)
    (ha : arcs R S = 2 * e) (hx : 0 < x) (hd : ∀ u ∈ S, deg R S u ≤ x) :
    shiftedZ R S ≤ ShiftedFinite.phi x e := by
  have h := shifted_z_le S x e hs ha hx hd
  unfold shiftedZ
  omega

open scoped Classical in
theorem shiftedZ_split {G : V → V → Prop} (ho : oriented G) {A B : Finset V}
    (hd : Disjoint A B) (X Y : ℤ)
    (hA : ∀ u ∈ A, deg (jj G A B) (A ∪ B) u ≤ X)
    (hB : ∀ u ∈ B, deg (jj G A B) (A ∪ B) u ≤ Y) :
    2 * shiftedZ (jj G A B) (A ∪ B) ≤
      phi2 (adj G) A + phi2 (adj G) B + (4 * (X + Y) - 4) * miss G A B := by
  have h1 : phi2 (jj G A B) (A ∪ B) ≤
      phi2 (adj G) A + phi2 (adj G) B + (4 * (X + Y) - 4) * miss G A B :=
    coreJ_phi2_split (adj_symm0 ho) hd X Y hA hB
  apply le_trans _ h1
  have h2 := core_tri6_nonneg (jj G A B) (A ∪ B)
  unfold shiftedZ phi2
  omega

end FonDerFlaassV2
