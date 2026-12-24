/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Core.SubstrateActionVariation

/-! # Joint coordinate forces and centered update -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

variable [Fintype S] [Fintype E]

/-- Real and imaginary coordinate probes for the unit kinetic metric. -/
def probe (x : S) (i : Fin 3) (z : ℂ) : S → C3 := by
  classical
  exact fun y j => if y = x ∧ j = i then z else 0

/-- The negative directional derivatives in the two real coordinates. -/
def force (s : State S) (b : E → Bond S) (v : ℂ → State S) : ℂ :=
  ⟨-substratePotentialFirstVariation 19 s (v 1) b,
   -substratePotentialFirstVariation 19 s (v Complex.I) b⟩

/-- Native acceleration at B = 1, evaluated before restricting any component. -/
def acceleration (s : State S) (b : E → Bond S) : State S :=
  ⟨fun x i => force s b (fun z => ⟨probe x i z, 0⟩),
   fun x i => force s b (fun z => ⟨0, probe x i z⟩)⟩

theorem force_derivative (s : State S) (b : E → Bond S) (v : ℂ → State S) (z : ℂ) :
    AnalyticHasDerivAt (fun t => substratePotential 19 (stateLine s (v z) t) b)
      (substratePotentialFirstVariation 19 s (v z) b) 0 :=
  substrate_potential_hasDerivAt 19 s (v z) b

/-- One position - Verlet step for the two fields. -/
def advance (h : ℝ) (b : E → Bond S) (old now : State S) : State S :=
  let a := acceleration now b
  ⟨fun x i => 2 * now.psi x i - old.psi x i + (h : ℂ)^2 * a.psi x i,
   fun x i => 2 * now.chi x i - old.chi x i + (h : ℂ)^2 * a.chi x i⟩

end
end LeanGauge
