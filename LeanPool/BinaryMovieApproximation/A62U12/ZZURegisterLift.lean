/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZTEmissionRows

/-! Multiple CP7 color families may use different target rows and thresholds.
A register state's readout may be many-to-one. The sole population premise
is a finite fiber-mass identity, never an identity of time/path laws. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Window A62U12.Mark MeasureTheory
open scoped ENNReal NNReal
variable {C M X : Type*} [Fintype C] [Fintype M] [Fintype X] [DecidableEq C] [DecidableEq M]
    [MeasurableSpace M] [MeasurableSpace X] [MeasurableSingletonClass X]
omit [MeasurableSpace M] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem fiber_expect (c : X → C) (m : X → M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞) (p : C → M → ℝ≥0∞)
    (fib : ∀ i j, (∑ x, if c x = i ∧ m x = j then r x else 0) = w i * p i j)
    (v : C → M → ℝ≥0∞) : (∑ x, r x * v (c x) (m x)) = ∑ i, w i * ∑ j, p i j * v i j := by
  let term (i : C) (j : M) (x : X) := (if c x = i ∧ m x = j then r x else 0) * v i j
  have eq (i : C) (j : M) : w i * p i j * v i j = ∑ x, term i j x := by
    rw [← fib, Finset.sum_mul]
  simp only [Finset.mul_sum, ← mul_assoc, eq]
  calc
    _ = ∑ x, ∑ i, ∑ j, term i j x := by simp [term, ite_mul, ite_and]
    _ = ∑ i, ∑ x, ∑ j, term i j x := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x, term i j x := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
/-- Lift the per-class duration comparisons along a state-to-class and state-to-mark assignment. -/
def liftRows {a : ℝ} {e : ℝ≥0∞} (c : X → C) (m : X → M) (r : X → ℝ≥0∞) (w : C → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (u : C → Rows M a e)
    (fib : ∀ i j, (∑ x, if c x = i ∧ m x = j then r x else 0) = w i * (u i).r j) : Rows X a e := by
  let pull (v : C→Marked M→ℝ≥0∞) (z : Marked X) := v (c z.1) (m z.1,z.2)
  have mp (v : C→Marked M→ℝ≥0∞) (mv : ∀ i,Measurable (v i)) : Measurable (pull v) :=
    measurable_from_prod_countable_right (fun x => (show Measurable (fun t : ℝ≥0 => v (c x)
      (m x,t)) from (mv (c x)).comp measurable_prodMk_left))
  have ex := fiber_expect c m r w (fun i => (u i).r) fib
  have pool (v : C→Marked M→ℝ≥0∞) (p : ∀ i t,∑ j,(u i).r j*v i (j,t)=lift age t) (t : ℝ≥0) :
      ∑ x,r x*pull v (x,t)=lift age t := by
    rw [show (∑ x,r x*pull v (x,t))=∑ i,w i*∑ j,(u i).r j*v i (j,t) from ex (fun i j => v i (j,t))]
    simp only [p,←Finset.sum_mul,hw,one_mul]
  refine ⟨r,pull (fun i => (u i).f),pull (fun i => (u i).q),pull (fun i => (u i).b),?_,
    mp _ (fun i => (u i).mf),mp _ (fun i => (u i).mq),mp _ (fun i => (u i).mb),
    fun x => (u (c x)).f1 (m x),fun x => (u (c x)).q1 (m x),fun z => (u _).fb _,fun z => (u _).qb _,
    fun z => (u _).fq _,fun z => (u _).qf _,pool _ (fun i => (u i).poolf),pool _ (fun i =>
      (u i).poolq),
    fun x => (u (c x)).ordinary (m x),fun x => (u (c x)).weighted (m x)⟩
  simpa only [mul_one,(u _).r1,hw] using ex (fun _ _ => 1)
end A62U12.Bridge
