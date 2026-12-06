/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185CutScan.Forward

/-! Countable normalized intermediate rows, composed with a finite
output channel. Absolute control is provided before exchanging sums. -/

@[expose] public section

noncomputable section
open C185Fine Finset
namespace C185Reverse

/-- Every kernel row is nonnegative and has sum one. -/
def CountRows {X Y : Type*} (K : X → Y → ℝ) : Prop :=
  ∀ x, (∀ y,0≤K x y) ∧ HasSum (K x) 1

/-- Compose two kernels by summing over the intermediate state. -/
def finish {X Y Z : Type*} (K : X → Y → ℝ) (L : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑' y, K x y*L y z

theorem finite_entry_le {Y Z : Type*} [Fintype Z] {L : Y → Z → ℝ}
    (hL : Rows L) (y : Y) (z : Z) : L y z≤1 := by
  rw [←(hL y).2]
  exact single_le_sum (fun w _ => (hL y).1 w) (mem_univ z)

theorem finish_summable {X Y Z : Type*} [Fintype Z] {K : X → Y → ℝ} {L : Y → Z → ℝ}
    (hK : CountRows K) (hL : Rows L) (x : X) (z : Z) :
    Summable (fun y => K x y*L y z) :=
  Summable.of_nonneg_of_le (fun y=>mul_nonneg ((hK x).1 y) ((hL y).1 z))
    (fun y=>mul_le_of_le_one_right ((hK x).1 y) (finite_entry_le hL y z)) (hK x).2.summable

theorem finish_rows {X Y Z : Type*} [Fintype Z] {K : X → Y → ℝ} {L : Y → Z → ℝ}
    (hK : CountRows K) (hL : Rows L) : Rows (finish K L) := by
  intro x
  refine ⟨fun z=>tsum_nonneg (fun y=>mul_nonneg ((hK x).1 y) ((hL y).1 z)),?_⟩
  unfold finish
  rw [←Summable.tsum_finsetSum (fun z _=>finish_summable hK hL x z)]
  simp_rw [←mul_sum,(hL _).2,mul_one]
  exact (hK x).2.tsum_eq

theorem finish_action {X Y Z : Type*} [Fintype Z] {K : X → Y → ℝ} {L : Y → Z → ℝ}
    (hK : CountRows K) (hL : Rows L) {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) (hf : Summable f) :
    runK f (finish K L)=runK (runK f K) L := by
  funext z
  let F (x : X) (y : Y) := f x*K x y*L y z
  have maj : Summable (fun xy : X×Y => f xy.1*K xy.1 xy.2) := by
    apply (summable_prod_of_nonneg (fun xy=>mul_nonneg (hn xy.1) ((hK xy.1).1 xy.2))).mpr
    refine ⟨fun x=>(hK x).2.summable.mul_left (f x),?_⟩
    simp_rw [tsum_mul_left,(hK _).2.tsum_eq,mul_one]
    exact hf
  have j : Summable (Function.uncurry F) :=
    Summable.of_nonneg_of_le (fun xy=>mul_nonneg (mul_nonneg (hn xy.1) ((hK xy.1).1 xy.2)) ((hL
      xy.2).1 z))
      (fun xy=>mul_le_of_le_one_right (mul_nonneg (hn xy.1) ((hK xy.1).1 xy.2))
        (finite_entry_le hL xy.2 z)) maj
  have l (x : X) : Summable (F x) := j.prod_factor x
  have r (y : Y) : Summable (fun x=>F x y) := j.prod_symm.prod_factor y
  change (∑' x, f x*(∑' y,K x y*L y z))=(∑' y,(∑' x,f x*K x y)*L y z)
  simp_rw [←tsum_mul_left,←tsum_mul_right]
  simpa only [F,mul_assoc] using (j.tsum_comm' l r).symm

end C185Reverse
