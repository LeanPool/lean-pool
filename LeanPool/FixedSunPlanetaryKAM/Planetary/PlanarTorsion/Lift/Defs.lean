/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.Assemble
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Hamiltonian.Chart
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.QuarticFlow
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.RealFlow.Variational

/-!
# Planar quartic torsion: the lifted slow flow, definitions and coordinates

Blueprint P, Part 11b (`bpP:p11b:lift-map`).  The signed definitions `p11cLiftFlow` and
`p11cTube` (signed) and the coordinate API of the assembled
`(φ, q; I, p)` phase space `Phase (2 + 2)`: the action, angle and slow components of a point, the
Hamiltonian `p11cLHam chi w = chi (I w) (z w)` of the full lift, and its Hamiltonian field in
terms of the partial derivatives of `chi`.
-/

@[expose] public noncomputable section

open Set Metric Real MeasureTheory Function
open scoped ContDiff Topology

namespace KAM.Planetary

open KAM KAM.Kepler KAM.ODE

/-- Slow flow lifted in the frozen (phi,q;I,p) coordinate order. -/
def p11cLiftFlow (chi : (Fin 2 → ℝ) → Phase 2 → ℝ) (w : Phase (2 + 2)) : Phase (2 + 2) :=
  let I : Fin 2 → ℝ := fun i => w.2 (Fin.castAdd 2 i)
  let lam : Fin 2 → ℝ := fun i => w.1 (Fin.castAdd 2 i)
  let z : Phase 2 := (fun i => w.1 (Fin.natAdd 2 i), fun i => w.2 (Fin.natAdd 2 i))
  let Y := p11cFlow chi I 1 z
  let g : Fin 2 → ℝ := fun i => ∫ t in (0 : ℝ)..1,
    fderiv ℝ (fun J => chi J (p11cFlow chi I t z)) I (Pi.single i 1)
  assemble I (lam + g) Y.2 Y.1

/-- Tube of parameter and phase points on which the lifted chart is defined. -/
def p11cTube (O : Set (Fin 2 → ℝ)) (r : ℝ) : Set (Phase (2 + 2)) :=
  {w | (fun i => w.2 (Fin.castAdd 2 i)) ∈ O ∧
    p11cSlowLength (fun i => w.1 (Fin.natAdd 2 i), fun i => w.2 (Fin.natAdd 2 i)) < r}

/-- The action component of a point of `Phase (2 + 2)`. -/
def p11cLAct (w : Phase (2 + 2)) : Fin 2 → ℝ := fun i => w.2 (Fin.castAdd 2 i)

/-- The angle component of a point of `Phase (2 + 2)`. -/
def p11cLAng (w : Phase (2 + 2)) : Fin 2 → ℝ := fun i => w.1 (Fin.castAdd 2 i)

/-- The slow component of a point of `Phase (2 + 2)`. -/
def p11cLSlow (w : Phase (2 + 2)) : Phase 2 :=
  (fun i => w.1 (Fin.natAdd 2 i), fun i => w.2 (Fin.natAdd 2 i))

/-- The Hamiltonian of the full lift: only the actions and the slow variables enter. -/
def p11cLHam {O : Set (Fin 2 → ℝ)} (chi : QuarticFamily O) (w : Phase (2 + 2)) : ℝ :=
  chi.eval (p11cLAct w) (p11cLSlow w)

/-- The open set where the lifted Hamiltonian is analytic. -/
def p11cLDom (O : Set (Fin 2 → ℝ)) : Set (Phase (2 + 2)) := {w | p11cLAct w ∈ O}

/-- The partial derivative of `chi` in the action direction `i`, at fixed slow variable. -/
def p11cLDI {O : Set (Fin 2 → ℝ)} (chi : QuarticFamily O) (u : (Fin 2 → ℝ) × Phase 2)
    (i : Fin 2) : ℝ :=
  fderiv ℝ (fun v : (Fin 2 → ℝ) × Phase 2 => chi.eval v.1 v.2) u (Pi.single i 1, 0)

theorem p11cL_act_assemble (I lam : Fin 2 → ℝ) (z : Phase 2) :
    p11cLAct (assemble I lam z.2 z.1) = I := by
  funext i; simp [p11cLAct, assemble]

theorem p11cL_ang_assemble (I lam : Fin 2 → ℝ) (z : Phase 2) :
    p11cLAng (assemble I lam z.2 z.1) = lam := by
  funext i; simp [p11cLAng, assemble]

theorem p11cL_slow_assemble (I lam : Fin 2 → ℝ) (z : Phase 2) :
    p11cLSlow (assemble I lam z.2 z.1) = z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [p11cLSlow, assemble]

theorem p11cL_assemble_eq (w : Phase (2 + 2)) :
    assemble (p11cLAct w) (p11cLAng w) (p11cLSlow w).2 (p11cLSlow w).1 = w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> refine Fin.addCases ?_ ?_ j <;>
    intro i <;> simp [assemble, p11cLAct, p11cLAng, p11cLSlow]

theorem p11cL_tube_iff (O : Set (Fin 2 → ℝ)) (r : ℝ) (w : Phase (2 + 2)) :
    w ∈ p11cTube O r ↔ p11cLAct w ∈ O ∧ p11cSlowLength (p11cLSlow w) < r := Iff.rfl

theorem p11cL_liftFlow_eq (chi : (Fin 2 → ℝ) → Phase 2 → ℝ) (w : Phase (2 + 2)) :
    p11cLiftFlow chi w =
      assemble (p11cLAct w)
        (p11cLAng w + fun i => ∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun J => chi J (p11cFlow chi (p11cLAct w) t (p11cLSlow w)))
            (p11cLAct w) (Pi.single i 1))
        (p11cFlow chi (p11cLAct w) 1 (p11cLSlow w)).2
        (p11cFlow chi (p11cLAct w) 1 (p11cLSlow w)).1 := rfl

end KAM.Planetary

end
