/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The Kuramoto energy and its second derivative along a line in phase space. -/

@[expose] public section

noncomputable section
namespace Twist

variable {V : Type} [Fintype V]

/-- Each undirected edge occurs in both orientations, hence the factor 1/2. -/
def energy (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) : ℝ :=
  (∑ u, ∑ v ∈ G.neighborFinset u, (1 - Real.cos (θ u - θ v))) / 2

/-- The Hessian of the energy evaluated twice on the direction x. -/
def form (G : SimpleGraph V) [DecidableRel G.Adj] (θ x : V → ℝ) : ℝ :=
  (∑ u, ∑ v ∈ G.neighborFinset u, Real.cos (θ u - θ v) * (x u - x v) ^ 2) / 2

omit [Fintype V] in
private theorem phaseDiff_deriv (θ x : V → ℝ) (u v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (θ u + s * x u) - (θ v + s * x v)) (x u - x v) t := by
  have h (i : V) : HasDerivAt (fun s : ℝ => θ i + s * x i) (x i) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x i)).const_add (θ i)
  exact (h u).sub (h v)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (θ x : V → ℝ)

/-- The first derivative at any point on the line. -/
theorem hasDerivAt_energy (t : ℝ) :
    HasDerivAt (fun s : ℝ => energy G (fun u => θ u + s * x u))
      ((∑ u, ∑ v ∈ G.neighborFinset u,
        Real.sin ((θ u + t * x u) - (θ v + t * x v)) * (x u - x v)) / 2) t := by
  unfold energy
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro u _
  apply HasDerivAt.fun_sum
  intro v _
  simpa only [neg_mul, neg_neg] using (phaseDiff_deriv θ x u v t).cos.const_sub 1

/-- Existence and value of the second directional derivative at θ. -/
theorem hasDerivAt_deriv_energy :
    HasDerivAt (deriv (fun s : ℝ => energy G (fun u => θ u + s * x u))) (form G θ x) 0 := by
  rw [funext (fun t => (hasDerivAt_energy G θ x t).deriv)]
  unfold form
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro u _
  apply HasDerivAt.fun_sum
  intro v _
  simpa only [zero_mul, add_zero, mul_assoc, sq] using
    (phaseDiff_deriv θ x u v 0).sin.mul_const (x u - x v)

/-- The model's quadratic form agrees with the actual second derivative. -/
theorem deriv_deriv_energy :
    deriv (deriv (fun s : ℝ => energy G (fun u => θ u + s * x u))) 0 = form G θ x :=
  (hasDerivAt_deriv_energy G θ x).deriv

end Twist
