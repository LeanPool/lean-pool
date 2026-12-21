/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzziExitOperator

/-! Supports the binary-movie formalization, beginning with `farGate`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
/-- From the B state beyond the nearest complete A: k remaining (B,A) pairs. -/
def farGate (u v z : ℝ) : ℕ→X→ℝ
  | 0 => fun _ => 1
  | k+1 => visit C b 0 z (visit C (opp b) u v (farGate u v z k))
/-- Gate weighting obtained by following an opposite-color visit with the far-flank test. -/
def nearGate (u v z : ℝ) (k : ℕ) := visit C (opp b) u v (farGate C b u v z k)
theorem far_bounds {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (k : ℕ) :
    ∀ x,farGate C b u v z k x∈Icc 0 1 := by
  induction k with
  | zero => intro x;exact ⟨zero_le_one,le_rfl⟩
  | succ k ih => exact visit_bounds C b le_rfl hz (visit_bounds C (opp b) hu hv ih)
theorem near_bounds {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (k : ℕ) :
    ∀ x,nearGate C b u v z k x∈Icc 0 1 :=
  visit_bounds C (opp b) hu hv (far_bounds C b hu hv hz k)
theorem physical_guard {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (k : ℕ) (j : Inside
    (opp b)) :
    nearGate (reversedRival C) b u v z k j ≤ ∑ i,liveK (reversedRival C) (opp b) u j i :=
  (visit_guard (reversedRival C) (opp b) hu hv (far_bounds (reversedRival C) b hu hv hz k) j).2
/-- Total exit rate to outside states weighted by the supplied destination payoff. -/
def outPay (y : X → ℝ) (j : Inside b) := ∑ e : X,(if b e then 0 else C.rate j e)*y e
theorem exitD_pay (y : X → ℝ) (p : ℝ) (x : Inside b) :
    exitD C b y p x=∑ j,liveK C b p x j*outPay C b y j := by
  simp only [exitD,outPay,Finset.mul_sum,mul_assoc]
/--
The finite inside-state sum in a killed exit density commutes with advancing the silent clock.
-/
theorem exitD_add (w : X → ℝ) (p q : ℝ) (j : Inside b) :
    exitD C b w (p + q) j = ∑ x, liveK C b p j x * exitD C b w q x := by
  simp only [exitD_pay, live_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
/-- Eliminate the unobserved state of the origin in a split sojourn of color b.
Time p is to the next flip, a to the previous. No Palm or independence premise. -/
theorem split_live (w : X → ℝ) (p a : ℝ) (j : Inside b) :
    (∑ x : Inside b,C.π x*exitD (reversedRival C) b w a x*liveK C b p x j)=
      C.π j*exitD (reversedRival C) b w (p+a) j := by
  rw [exitD_add,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  have eq := reverse_propagator C b p x j
  change C.π x*liveK C b p x j=C.π j*liveK (reversedRival C) b p j x at eq
  linear_combination exitD (reversedRival C) b w a x*eq
theorem two_sided_split (w y : X → ℝ) (p a : ℝ) :
    (∑ x : Inside b,C.π x*exitD (reversedRival C) b w a x*exitD C b y p x)=
      ∑ j : Inside b,C.π j*exitD (reversedRival C) b w (p+a) j*outPay C b y j := by
  simp only [exitD_pay C b y,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm];simp_rw [←Finset.sum_mul,split_live]
end A62U12.Ideal
