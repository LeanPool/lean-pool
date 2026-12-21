/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzrGuardedInverse

/-! Supports the binary-movie formalization, beginning with `pointPass`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
/-- A pure start at an actual microstate, left transient if the color never exits. -/
def pointPass (x : Inside d) : Passage (Inside d) X :=
  colorPassage C d (fun i => if i=x then 1 else 0) (fun _ => by split <;> norm_num)
/-- Surviving transition matrix inside the color region over time `t`. -/
def liveK (t : ℝ) (x y : Inside d) := propM (killedQ (priorPass C d)) t x y
theorem live_cont (x y : Inside d) : Continuous (fun t => liveK C d t x y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_const (killedQ
      (priorPass C d)) t) x) y).continuousAt
theorem live_add (p q : ℝ) (x j : Inside d) :
    liveK C d (p+q) x j=∑ y,liveK C d p x y*liveK C d q y j := by
  unfold liveK propM;rw [exp_time_add,Matrix.mul_apply]
theorem point_age (x i : Inside d) (t : ℝ) : ageRow (pointPass C d x) t i=liveK C d t x i := by
  unfold ageRow;change (∑ j,(if j=x then 1 else 0)*liveK C d t j i)=_
  simp [ite_mul]
/-- Density of a color exit, with a continuation that depends on the arrival microstate. -/
def exitD (w : X → ℝ) (t : ℝ) (x : Inside d) :=
  ∑ j : Inside d,∑ e : X,liveK C d t x j*(if d e then 0 else C.rate j e)*w e
theorem exitD_point (w : X → ℝ) (t : ℝ) (x : Inside d) :
    exitD C d w t x=successDensity (pointPass C d x) (fun _ e => w e) t := by
  simp only [successDensity,point_age];rfl
theorem exitD_cont (w : X → ℝ) (x : Inside d) : Continuous (fun t => exitD C d w t x) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun _ _ => ((live_cont C d x j).mul
    continuous_const).mul continuous_const
theorem exitD_mass {l r : ℝ} (x : Inside d) :
    (∫ t in l..r, exitD C d (fun _ => 1) t x) =
      (∑ j, liveK C d l x j) - (∑ j, liveK C d r x j) := by
  let P := pointPass C d x
  have eq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
      (fun t _ => (mass_balance P t).neg)
      (by
        simpa only [neg_neg, P, ← exitD_point] using
          (exitD_cont C d (fun _ => 1) x).intervalIntegrable l r)
  simp only [neg_neg, P, Pi.neg_apply, ageMass, point_age, ← exitD_point] at eq
  linarith
/-- Native probability operator for one complete witnessed duration in (l,r]. -/
def visit (l r : ℝ) (w : X → ℝ) (x : X) :=
  if h : d x=true then ∫ t in l..r,exitD C d w t ⟨x,h⟩ else 0
theorem visit_at (l r : ℝ) (w : X → ℝ) (x : Inside d) :
    visit C d l r w x=∫ t in l..r,exitD C d w t x := by simp [visit,x.property]
theorem visit_guard {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) {w : X → ℝ} (hw : ∀ e,
    w e ∈ Icc 0 1) (x : Inside d) :
    0≤visit C d l r w x ∧ visit C d l r w x≤∑ j,liveK C d l x j := by
  rw [visit_at]
  have v (t : ℝ) (nn : 0≤t) := success_le_exit (pointPass C d x) (fun _ e => w e) (fun _ e => hw
    e) t nn
  simp only [←exitD_point] at v
  refine ⟨intervalIntegral.integral_nonneg hr (fun t ht => (v t (hl.trans ht.1)).1),?_⟩
  have le := intervalIntegral.integral_mono_on (μ:=volume) hr ((exitD_cont C d w
    x).intervalIntegrable ..)
    ((exitD_cont C d (fun _ => 1) x).intervalIntegrable ..) (fun t ht => (v t (hl.trans ht.1)).2)
  rw [exitD_mass] at le
  exact le.trans (sub_le_self _ (Finset.sum_nonneg (fun j _ => killed_kernel_nonneg (priorPass C d)
    (hl.trans hr) x j)))
theorem live_subprob {l : ℝ} (hl : 0 ≤ l) (x : Inside d) : ∑ j,liveK C d l x j≤1 := by
  have h:=exitD_mass C d (l:=0) (r:=l) x
  have nn := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t => exitD C d
    (fun _ => 1) t x) hl (fun t ht => by
    rw [exitD_point];exact (success_le_exit _ _ (fun _ _ => ⟨zero_le_one,le_rfl⟩) t ht.1).1)
  have e : (∑ j,liveK C d 0 x j)=1 := by simp [liveK,propM,Matrix.one_apply]
  linarith
theorem visit_bounds {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) {w : X → ℝ} (hw : ∀ e,
    w e ∈ Icc 0 1) (x : X) :
    visit C d l r w x∈Icc 0 1 := by
  by_cases h : d x=true
  · obtain ⟨a,b⟩ := visit_guard C d hl hr hw ⟨x,h⟩
    exact ⟨a,b.trans (live_subprob C d hl ⟨x,h⟩)⟩
  · simp [visit,h]
end A62U12.Ideal
