/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Survival
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Exact time composition of the finite-lattice imaginary-time operator -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

/-- At zero elapsed imaginary time the finite-lattice evolution is the
identity matrix, for every static potential. -/
theorem periodic_evolution_zero (L : ℕ) [NeZero L]
    (V : Site L → ℝ) :
    NormedSpace.exp ((0 : ℝ) • generator L V) = 1 := by
  simp

/-- The exact static-potential imaginary-time operators compose without
assuming a stochastic interpretation of the native real-time action. -/
theorem periodic_evolution_semigroup (L : ℕ) [NeZero L]
    (V : Site L → ℝ) (t u : ℝ) :
    NormedSpace.exp ((t + u) • generator L V) =
      NormedSpace.exp (t • generator L V) *
        NormedSpace.exp (u • generator L V) := by
  have hc : Commute (t • generator L V) (u • generator L V) :=
    ((Commute.refl (generator L V)).smul_left t).smul_right u
  simpa only [add_smul] using Matrix.exp_add_of_commute
    (t • generator L V) (u • generator L V) hc

/-- Evolving a payoff for two intervals is the same as evolving it for
their sum. The order is explicit even on small periodic cells with self-jumps. -/
theorem periodic_payoff_composition (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) (t u : ℝ) (x : Site L) :
    ((NormedSpace.exp ((t + u) • generator L V) *ᵥ f) x) =
      ((NormedSpace.exp (t • generator L V) *ᵥ
        (NormedSpace.exp (u • generator L V) *ᵥ f)) x) := by
  rw [periodic_evolution_semigroup]
  exact (congrFun (Matrix.mulVec_mulVec f
    (NormedSpace.exp (t • generator L V))
    (NormedSpace.exp (u • generator L V))) x).symm

/-- At nonnegative times, a nonnegative killing potential makes the
survival payoff nonincreasing as time is extended. -/
theorem periodic_survival_antitone_time (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t u : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    ((NormedSpace.exp ((t + u) • generator L V) *ᵥ (fun _ => 1)) x) ≤
      ((NormedSpace.exp (t • generator L V) *ᵥ (fun _ => 1)) x) := by
  have hbound (y : Site L) := periodic_payoff_bounds L V (fun _ => 1)
    hrate hu hV0 hV (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ => ⟨by norm_num, le_rfl⟩) y
  rw [periodic_payoff_composition]
  exact periodic_payoff_mono_terminal L V
    (NormedSpace.exp (u • generator L V) *ᵥ (fun _ => 1))
    (fun _ => 1) hrate ht hV
    (fun y => (hbound y).1) (fun y => (hbound y).2) x

end
end C19FeynmanKac
