/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreParity

/-! # Outer Pay -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Sum an exterior three-vertex contribution over all ordered triples in `S`. -/
def outerTriple (S : Finset V) (f : V → V → V → ℤ) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w

open scoped Classical in
private theorem outerTriple_rotate (S : Finset V) (f : V → V → V → ℤ) :
    outerTriple S (fun u v w => f v w u) = outerTriple S f := by
  unfold outerTriple
  calc
    _ = ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, f v w u := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open scoped Classical in
private theorem outerTriple_swap (S : Finset V) (f : V → V → V → ℤ) :
    outerTriple S (fun u v w => f v u w) = outerTriple S f := by
  unfold outerTriple
  exact Finset.sum_comm

open scoped Classical in
private theorem outerTriple_add (S : Finset V) (f g : V → V → V → ℤ) :
    outerTriple S (fun u v w => f u v w + g u v w) =
      outerTriple S f + outerTriple S g := by
  simp [outerTriple, Finset.sum_add_distrib]

open scoped Classical in
private theorem outerTriple_le (S : Finset V) (f g : V → V → V → ℤ)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, f u v w ≤ g u v w) :
    outerTriple S f ≤ outerTriple S g :=
  Finset.sum_le_sum fun u hu =>
    Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => h u hu v hv w hw

open scoped Classical in
/-- The pair has opposite types and does not contribute an edge of the exterior relation. -/
def outerCrossFree (R : V → V → Prop) (P : V → Prop) (u w : V) : Prop :=
  ¬(P u ↔ P w) ∧ ¬ R u w

open scoped Classical in
/-- The first two vertices form an edge of the same selected type opposite to the third vertex's
type. -/
def outerDemand (R : V → V → Prop) (P Sel : V → Prop) (u v w : V) : Prop :=
  Sel u ∧ Sel v ∧ (P u ↔ P v) ∧ ¬(P u ↔ P w) ∧ R u v

open scoped Classical in
private def outerOddPay (R : V → V → Prop) (P Sel : V → Prop) (u v w : V) : ℤ :=
  bit (outerDemand R P Sel u v w ∧ (R u w ↔ R v w))

open scoped Classical in
private def outerCrossPay (R : V → V → Prop) (P Sel : V → Prop) (u v w : V) : ℤ :=
  bit (outerDemand R P Sel u v w ∧ ¬ R u w ∧ R v w)

open scoped Classical in
private theorem outerDemand_swap {R : V → V → Prop} (hR : symm0 R)
    (P Sel : V → Prop) (u v w : V) :
    outerDemand R P Sel u v w ↔ outerDemand R P Sel v u w := by
  constructor
  · rintro ⟨hu, hv, hp, hq, hr⟩
    exact ⟨hv, hu, hp.symm, fun h => hq (hp.trans h), hR.2 _ _ hr⟩
  · rintro ⟨hv, hu, hp, hq, hr⟩
    exact ⟨hu, hv, hp.symm, fun h => hq (hp.trans h), hR.2 _ _ hr⟩

open scoped Classical in
private theorem outerDemand_split {R : V → V → Prop} (hR : symm0 R)
    (P Sel : V → Prop) (u v w : V) :
    bit (outerDemand R P Sel u v w) =
      outerOddPay R P Sel u v w + outerCrossPay R P Sel u v w +
        outerCrossPay R P Sel v u w := by
  unfold outerOddPay outerCrossPay
  rw [← outerDemand_swap hR P Sel u v w]
  by_cases hd : outerDemand R P Sel u v w <;>
    by_cases hu : R u w <;> by_cases hv : R v w <;> norm_num [bit, hd, hu, hv]

open scoped Classical in
private theorem outerOddPay_cycle {R : V → V → Prop} (hR : symm0 R)
    (P Sel : V → Prop) (u v w : V) :
    outerOddPay R P Sel u v w + outerOddPay R P Sel v w u +
      outerOddPay R P Sel w u v ≤ coreOddBit (R u v) (R u w) (R v w) := by
  have hsuv : R v u ↔ R u v := ⟨hR.2 _ _, hR.2 _ _⟩
  have hsuw : R w u ↔ R u w := ⟨hR.2 _ _, hR.2 _ _⟩
  have hsvw : R w v ↔ R v w := ⟨hR.2 _ _, hR.2 _ _⟩
  by_cases hu : P u <;> by_cases hv : P v <;> by_cases hw : P w <;>
    by_cases huv : R u v <;> by_cases huw : R u w <;> by_cases hvw : R v w <;>
    simp [outerOddPay, outerDemand, coreOddBit, bit, hsuv, hsuw, hsvw, hu, hv, hw, huv, huw,
      hvw] <;>
    split <;> omega

open scoped Classical in
theorem outer_pay_budget {R : V → V → Prop} (hR : symm0 R)
    (C : Finset V) (P Sel : V → Prop) (s : V → ℤ)
    (hs : ∀ u ∈ C, 0 ≤ s u)
    (hsize : ∀ u ∈ C, Sel u → ((C.filter (fun v => P u ↔ P v)).card : ℤ) ≤ s u) :
    3 * outerTriple C (fun u v w => bit (outerDemand R P Sel u v w)) ≤
      coreOdd6 R C + 3 * (∑ u ∈ C, ∑ w ∈ C,
        bit (outerCrossFree R P u w) * (s u + s w)) := by
  classical
  let O := outerOddPay R P Sel
  let D := outerCrossPay R P Sel
  let W : ℤ := ∑ u ∈ C, ∑ w ∈ C, bit (outerCrossFree R P u w) * s u
  have ho := outerTriple_le C
    (fun u v w => O u v w + O v w u + O w u v)
    (fun u v w => coreOddBit (R u v) (R u w) (R v w))
    (fun u _ v _ w _ => outerOddPay_cycle hR P Sel u v w)
  repeat rw [outerTriple_add] at ho
  have hrotate2 :
      outerTriple C (fun u v w => O w u v) = outerTriple C O := by
    calc
      _ = outerTriple C (fun u v w => O v w u) :=
        outerTriple_rotate C (fun u v w => O v w u)
      _ = _ := outerTriple_rotate C O
  simp only [outerTriple_rotate C O, hrotate2] at ho
  change outerTriple C O + outerTriple C O + outerTriple C O ≤ coreOdd6 R C at ho
  have hrow (u w : V) (hu : u ∈ C) :
      (∑ v ∈ C, D u v w) ≤ bit (outerCrossFree R P u w) * s u := by
    by_cases hcf : outerCrossFree R P u w
    · rw [show bit (outerCrossFree R P u w) = 1 by simp [bit, hcf], one_mul]
      by_cases huSel : Sel u
      · calc
          _ ≤ ∑ v ∈ C, bit (P u ↔ P v) := by
            apply Finset.sum_le_sum
            intro v _
            by_cases hp : P u ↔ P v
            · simp only [bit, hp, ite_true]
              exact bit_le_one _
            · simp [D, outerCrossPay, outerDemand, bit, hp]
          _ = ((C.filter (fun v => P u ↔ P v)).card : ℤ) := by
            calc
              _ = ∑ _v ∈ C.filter (fun v => P u ↔ P v), (1 : ℤ) := by
                rw [Finset.sum_filter]
                exact sum_congr rfl fun x _ => by by_cases h : P u ↔ P x <;> simp [bit, h]
              _ = _ := by simp
          _ ≤ s u := hsize u hu huSel
      · have hzero : (∑ v ∈ C, D u v w) = 0 := by
          apply Finset.sum_eq_zero
          intro v _
          simp [D, outerCrossPay, outerDemand, bit, huSel]
        rw [hzero]
        exact hs u hu
    · have hzero : (∑ v ∈ C, D u v w) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hbad : ¬(outerDemand R P Sel u v w ∧ ¬R u w ∧ R v w) := by
          rintro ⟨hbase, hn, _⟩
          exact hcf ⟨hbase.2.2.2.1, hn⟩
        simp [D, outerCrossPay, bit, hbad]
      simp [hzero, bit, hcf]
  have hcross : outerTriple C D ≤ W := by
    unfold outerTriple W
    apply Finset.sum_le_sum
    intro u hu
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hrow u w hu
  have hsym : (∑ u ∈ C, ∑ w ∈ C, bit (outerCrossFree R P u w) * (s u + s w)) =
      2 * W := by
    have hsym' (u w : V) : outerCrossFree R P w u ↔ outerCrossFree R P u w := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h1 e.symm, fun h => h2 (hR.2 _ _ h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h1 e.symm, fun h => h2 (hR.2 _ _ h)⟩
    simp only [mul_add, Finset.sum_add_distrib]
    have he : (∑ u ∈ C, ∑ w ∈ C, bit (outerCrossFree R P u w) * s w) = W := by
      rw [Finset.sum_comm]
      unfold W
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        rw [propext (hsym' u w)]
    rw [he]
    change W + W = 2 * W
    ring
  have hsplit : outerTriple C (fun u v w => bit (outerDemand R P Sel u v w)) =
      outerTriple C O + 2 * outerTriple C D := by
    unfold outerTriple
    simp only [outerDemand_split hR, Finset.sum_add_distrib]
    change outerTriple C O + outerTriple C D + outerTriple C (fun u v w => D v u w) =
      outerTriple C O + 2 * outerTriple C D
    rw [outerTriple_swap C D]
    ring
  rw [hsplit, hsym]
  omega

end Fdf
