/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZNParityReadout

/-! Disintegrate onto unequal mark alphabets. The whole stopped movie uses
the real entrance law pushed through the proven tagged-register fibers. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Bridge A62U12.Window A62U12.Mark A62U12.Accuracy A62U12.Physical
  MeasureTheory Set
open scoped ENNReal NNReal
variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]
    {M : C → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    [∀ i, MeasurableSpace (M i)] [MeasurableSpace X] [MeasurableSingletonClass X]
omit [∀ i : C, MeasurableSpace (M i)] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem dependent_expect (tag : X → Sigma M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞) (p : (i : C) → M i →
    ℝ≥0∞)
    (fib : ∀ q : Sigma M,(∑ x,if tag x=q then r x else 0)=w q.1*p q.1 q.2)
    (v : (i : C)→M i→ℝ≥0∞) :
    (∑ x,r x*v (tag x).1 (tag x).2)=∑ i,w i*∑ j,p i j*v i j := by
  let V (q : Sigma M) := v q.1 q.2
  have E (q : Sigma M) : (w q.1*p q.1 q.2)*V q=∑ x,(if tag x=q then r x else 0)*V q := by
    rw [←fib,Finset.sum_mul]
  calc
    _ = ∑ x,∑ q : Sigma M,(if tag x=q then r x else 0)*V q := by simp [V,ite_mul]
    _ = ∑ q : Sigma M,∑ x,(if tag x=q then r x else 0)*V q := Finset.sum_comm
    _ = _ := by simp only [←E,Fintype.sum_sigma,V,Finset.mul_sum,mul_assoc]
/-- Lift component duration rows to a finer state space with a dependent class-and-mark
assignment. -/
def dependentRows {a : ℝ} {e : ℝ≥0∞} (tag : X → Sigma M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (u : (i : C) → Rows (M i) a e)
    (fib : ∀ q : Sigma M,(∑ x,if tag x=q then r x else 0)=w q.1*(u q.1).r q.2) : Rows X a e := by
  let pull (v : (i : C)→Marked (M i)→ℝ≥0∞) (z : Marked X) := v (tag z.1).1 ((tag z.1).2,z.2)
  have mp (v : (i : C)→Marked (M i)→ℝ≥0∞) (mv : ∀ i,Measurable (v i)) : Measurable (pull v) :=
    measurable_from_prod_countable_right (fun x => (show Measurable (fun t : ℝ≥0 => v (tag x).1
      ((tag x).2,t)) from (mv (tag x).1).comp measurable_prodMk_left))
  have ex := dependent_expect tag r w (fun i => (u i).r) fib
  have pool (v : (i : C)→Marked (M i)→ℝ≥0∞) (p : ∀ i t,∑ j,(u i).r j*v i (j,t)=lift age t) (t :
    ℝ≥0) :
      ∑ x,r x*pull v (x,t)=lift age t := by
    rw [show (∑ x,r x*pull v (x,t))=∑ i,w i*∑ j,(u i).r j*v i (j,t) from ex (fun i j => v i (j,t))]
    simp only [p,←Finset.sum_mul,hw,one_mul]
  refine ⟨r,pull (fun i => (u i).f),pull (fun i => (u i).q),pull (fun i => (u i).b),?_,
    mp _ (fun i => (u i).mf),mp _ (fun i => (u i).mq),mp _ (fun i => (u i).mb),
    fun x => (u (tag x).1).f1 (tag x).2,fun x => (u
      (tag x).1).q1 (tag x).2,fun z => (u _).fb _,fun z => (u _).qb _,
    fun z => (u _).fq _,fun z => (u _).qf _,pool _ (fun i => (u i).poolf),pool _ (fun i =>
      (u i).poolq),
    fun x => (u (tag x).1).ordinary (tag x).2,fun x => (u (tag x).1).weighted (tag x).2⟩
  simpa only [mul_one,(u _).r1,hw] using ex (fun _ _ => 1)
end A62U12.Family
