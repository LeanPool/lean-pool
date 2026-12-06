/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-! Definitions used in the three public statements about the escaping set. -/

@[expose] public section

open Set Function Filter

namespace EremenkosConjecture.Palomar

/-- The points whose forward orbits tend to infinity. -/
def escapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z | Tendsto (fun n : ℕ => ‖(f^[n]) z‖) atTop atTop}

/-- An entire function which agrees with no complex polynomial. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z

/-- The points whose forward orbits are bounded. -/
def boundedOrbitSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ M : ℝ, ∀ n : ℕ, ‖(f^[n]) z‖ ≤ M}

/-- The points whose forward orbits are unbounded but do not tend to infinity. -/
def bungeeSet (f : ℂ → ℂ) : Set ℂ :=
  (boundedOrbitSet f ∪ escapingSet f)ᶜ

/-- The uniformity compatible with the topology of the Riemann sphere. -/
noncomputable instance sphereUniformSpace : UniformSpace (OnePoint ℂ) :=
  uniformSpaceOfCompactR1

/-- Points with an open neighbourhood on which the sphere-valued iterates
form an equicontinuous family. -/
def fatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    EquicontinuousOn
      (fun n (w : ℂ) => ((f^[n]) w : OnePoint ℂ)) U}

/-- The complement of the Fatou set. -/
def juliaSet (f : ℂ → ℂ) : Set ℂ := (fatouSet f)ᶜ

end EremenkosConjecture.Palomar
