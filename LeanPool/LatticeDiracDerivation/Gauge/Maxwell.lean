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

public import LeanPool.LatticeDiracDerivation.Core.Foundation

/-! # Noncompact plaquette action, local variation and conditional Maxwell limit -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Filter
/-- One temporal and three spatial directions. -/
abbrev Axis := Fin 4
/-- Integer spacetime lattice. -/
abbrev Site4 := Axis → ℤ
/-- Real link potential indexed by direction and starting site. -/
abbrev Potential := Axis → Site4 → ℝ

/-- Positive unit step along a coordinate axis. -/
def step (i : Axis) : Site4 := fun j => if j = i then 1 else 0

/-- Forward difference quotient. -/
def D (h : ℝ) (i : Axis) (f : Site4 → ℝ) (x : Site4) := (f (x + step i) - f x) / h

/-- Antisymmetric lattice derivative of a real potential. -/
def field (h : ℝ) (a : Potential) (i j : Axis) (x : Site4) :=
  D h i (a j) x - D h j (a i) x

theorem mixed (h : ℝ) (i j : Axis) (f : Site4 → ℝ) (x : Site4) :
    D h i (D h j f) x = D h j (D h i f) x := by
  unfold D
  rw [add_right_comm x (step i) (step j)]
  ring

theorem field_invariant (h : ℝ) (a : Potential) (s : Site4 → ℝ) (i j : Axis) (x : Site4) :
    field h (fun k y => a k y + D h k s y) i j x = field h a i j x := by
  have e := mixed h i j s x
  unfold field D
  unfold D at e
  linear_combination e

theorem bianchi (h : ℝ) (a : Potential) (i j k : Axis) (x : Site4) :
    D h i (field h a j k) x + D h j (field h a k i) x + D h k (field h a i j) x = 0 := by
  have e (u v w : Axis) : D h u (field h a v w) x =
      D h u (D h v (a w)) x - D h u (D h w (a v)) x := by
    unfold field D
    ring
  rw [e, e, e, mixed h i j, mixed h j k, mixed h k i]
  ring

/-- Minkowski signature, with time in slot zero. -/
def eta (i : Axis) : ℝ := if i = 0 then 1 else -1

/-- Vary the j link at x by t. For each transverse i there are two incident
plaquettes, with respective changes −t/h and +t/h. Parallel faces are omitted. -/
def localAction (h : ℝ) (a : Potential) (j : Axis) (x : Site4) (source t : ℝ) :=
  (∑ i : Axis, if i = j then 0 else
    -eta i * eta j / 2 * ((field h a i j x - t/h)^2 +
      (field h a i j (x-step i) + t/h)^2)) - source*t

/-- Contribution from direction i to the discrete field divergence. -/
def divergenceTerm (h : ℝ) (a : Potential) (j : Axis) (x : Site4) (i : Axis) :=
  eta i * eta j * ((field h a i j x - field h a i j (x-step i))/h)

theorem variation (h : ℝ) (a : Potential) (j : Axis) (x : Site4) (source : ℝ) :
    HasDerivAt (localAction h a j x source)
      ((∑ i, divergenceTerm h a j x i) - source) 0 := by
  unfold localAction
  apply HasDerivAt.sub
  · apply HasDerivAt.fun_sum
    intro i _
    by_cases e : i = j
    · subst i
      simp only [↓reduceIte, divergenceTerm, field, sub_self, zero_div, mul_zero]
      exact hasDerivAt_const _ _
    · simp only [ite_eq_right e]
      have dt := (hasDerivAt_id' (0 : ℝ)).div_const h
      have d1 := (dt.const_sub (field h a i j x)).pow 2
      have d2 := (dt.const_add (field h a i j (x-step i))).pow 2
      convert ((d1.add d2).const_mul (-eta i * eta j / 2)) using 1
      unfold divergenceTerm
      ring
  · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul source

theorem stationary_iff (h : ℝ) (a : Potential) (j : Axis) (x : Site4) (source : ℝ) :
    HasDerivAt (localAction h a j x source) 0 0 ↔
      ∑ i, divergenceTerm h a j x i = source := by
  have d := variation h a j x source
  constructor
  · exact fun e => sub_eq_zero.mp (d.unique e)
  · intro e
    rwa [e, sub_self] at d

/-- Limit passage requires convergence of each signed backward difference
along the refining sequence. No claim of stability or compactness is made. -/
theorem maxwell_limit (h : ℕ → ℝ) (a : ℕ → Potential) (j : Axis) (x : ℕ → Site4)
    (source : ℕ → ℝ) (current : ℝ) (partialF : Axis → ℝ)
    (stationary : ∀ n, HasDerivAt (localAction (h n) (a n) j (x n) (source n)) 0 0)
    (hs : Tendsto source atTop (nhds current))
    (hf : ∀ i, Tendsto (fun n => divergenceTerm (h n) (a n) j (x n) i)
      atTop (nhds (partialF i))) :
    ∑ i, partialF i = current := by
  have e := tendsto_finsetSum Finset.univ (fun i _ => hf i)
  simp only [(stationary_iff _ _ _ _ _).mp (stationary _)] at e
  exact tendsto_nhds_unique e hs

end
end LeanGauge
