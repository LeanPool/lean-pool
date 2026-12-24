/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Gauge.Maxwell

/-! # Exact current conservation and the incident plaquette variation -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

/-- Backward difference quotient on the spacetime grid. -/
def backward (h : ℝ) (i : Axis) (f : Site4 → ℝ) (x : Site4) := (f x - f (x - step i))/h

theorem back_comm (h : ℝ) (i j : Axis) (f : Site4 → ℝ) (x : Site4) :
    backward h i (backward h j f) x = backward h j (backward h i f) x := by
  unfold backward
  rw [show x - step i - step j = x - step j - step i by abel]
  ring

/-- Field component with both metric signs applied. -/
def raised (h : ℝ) (a : Potential) (i j : Axis) (x : Site4) :=
  eta i * eta j * field h a i j x

theorem discrete_continuity (h : ℝ) (a current : Potential)
    (he : ∀ j x, HasDerivAt (localAction h a j x (current j x)) 0 0) (x : Site4) :
    ∑ j, backward h j (current j) x = 0 := by
  have e (j : Axis) (y : Site4) :
      current j y = ∑ i, backward h i (raised h a i j) y := by
    rw [← (stationary_iff _ _ _ _ _).mp (he j y)]
    apply Finset.sum_congr rfl
    intro i _
    unfold divergenceTerm backward raised
    ring
  let term (j i : Axis) := backward h j (backward h i (raised h a i j)) x
  have s (j : Axis) : backward h j (current j) x = ∑ i, term j i := by
    rw [backward, e, e, ← Finset.sum_sub_distrib, Finset.sum_div]
    rfl
  have anti (i j : Axis) : term j i = -term i j := by
    unfold term
    rw [back_comm h j i]
    unfold backward raised field
    ring
  simp only [s]
  have neg : ∑ j, ∑ i, term j i = -(∑ j, ∑ i, term j i) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti i j
  linarith

/-- Change just one coordinate link at x. -/
def vary (a : Potential) (j : Axis) (x : Site4) (t : ℝ) : Potential :=
  fun i y => a i y + if i = j ∧ y = x then t else 0

theorem incident (h : ℝ) (a : Potential) (i j : Axis) (ne : i ≠ j) (x : Site4) (t : ℝ) :
    field h (vary a j x t) i j x = field h a i j x - t/h ∧
    field h (vary a j x t) i j (x-step i) = field h a i j (x-step i) + t/h := by
  have h1 : x + step i ≠ x := by
    intro e
    have eq := congrFun e i
    simp [step] at eq
  have h2 : x - step i ≠ x := by
    intro e
    have eq := congrFun e i
    simp [step] at eq
  simp [field, D, vary, ne, h1, h2]
  constructor <;> ring

end
end LeanGauge
