/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Denominator-cleared grid telescope for C173, equations (19)–(21)

This polynomial identity is coordinatewise over an arbitrary commutative ring.
Specialize to the reals with sigma = sqrt(2T) and sum over the sites. Steps
are a captured prefix, including the step containing the first exit.
No stochastic limit or normalization of a path law is asserted here.
-/

@[expose] public section
namespace C173.Call02
variable {A : Type} [Lean.Grind.CommRing A]

/-- Brownian increment, exact integrated harmonic force, and elapsed physical time. -/
structure Step (A : Type) where
  /-- The Brownian increment on this interval. -/
  dw : A
  /-- The exact integrated harmonic force on this interval. -/
  forceIntegral : A
  /-- The elapsed physical time of this interval. -/
  dt : A

/-- Actual harmonic state increment, not an Euler increment. -/
def dx (s : Step A) (sigma : A) : A := sigma * s.dw - s.forceIntegral

/-- The endpoint of a list of harmonic steps. -/
def endpoint (sigma x : A) : List (Step A) → A
  | [] => x
  | s :: ss => endpoint sigma (x + dx s sigma) ss

/-- Sum a left-state-dependent scalar row along the steps. -/
def sumRows (sigma : A) (row : A → Step A → A) (x : A) : List (Step A) → A
  | [] => 0
  | s :: ss => row x s + sumRows sigma row (x + dx s sigma) ss

/-- 8T times the dynamic Gaussian log-weight for one coordinate; the Gibbs tilt is separate. -/
def gridRow (g sigma x : A) (s : Step A) : A :=
  -4*g*x^3*(sigma*s.dw) - 2*g^2*x^6*s.dt

/-- Bulk, centered quadratic variation, cubic and quartic remainders after telescoping. -/
def actionRow (g T sigma x : A) (s : Step A) : A :=
  let d := dx s sigma
  (-4*g*x^3*s.forceIntegral + 12*g*T*x^2*s.dt - 2*g^2*x^6*s.dt
    + 6*g*x^2*(d^2 - 2*T*s.dt) + 4*g*x*d^3 + g*d^4)

/-- Exact pathwise grid identity including the initial quartic term. Use a bounded
predictable stopped prefix; stochastic work is only needed to pass the three
explicit centered or higher-order remainders to their limits. -/
theorem stopped_grid_log_telescope (g T sigma x : A) (ss : List (Step A)) :
    -2*g*x^4 + sumRows sigma (gridRow g sigma) x ss =
      -g*(x^4 + (endpoint sigma x ss)^4) + sumRows sigma (actionRow g T sigma) x ss := by
  induction ss generalizing x with
  | nil =>
    simp only [sumRows, endpoint]
    grind
  | cons s ss ih =>
    have h := ih (x + dx s sigma)
    simp only [sumRows, endpoint]
    unfold gridRow actionRow dx at *
    grind

end C173.Call02
