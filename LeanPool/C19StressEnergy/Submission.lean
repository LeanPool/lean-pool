/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19StressEnergy.SpatialFlux
meta import LeanPoolLinters.Challenge

/-! # Action-derived C19 energy transport -/

challenge_pair

open BigOperators LeanDirac C19Core.CoarseGraining StressEnergy

public theorem problem_energy_moment :
    ∀ {Site Edge Block : Type} [Fintype Site] [Fintype Edge] [Fintype Block]
      (coordinate : Block → ℝ) (p : Partition Site Block) (q v : State Site)
      (bond : Edge → Bond Site),
      HasDerivAt
        (fun t : ℝ => energyMoment coordinate p (stateLine q v t)
          (stateLine v (LeanGauge.acceleration q bond) t) bond)
        (energyCurrent coordinate p q v bond) 0 := by
  intro Site Edge Block _ _ _ coordinate p q v bond
  exact StressEnergy.energyMoment_hasDerivAt coordinate p q v bond

public theorem problem_centered_balance :
    ∀ {Site Edge Block : Type} [Fintype Site] [Fintype Edge] [Fintype Block]
      (coordinate : Block → ℝ) (p : Partition Site Block) (h : ℝ) (_hh : h ≠ 0)
      (old now : State Site) (bond : Edge → Bond Site),
      let next := LeanGauge.advance h bond old now
      energyMoment coordinate p next (stepVelocity h now next) bond -
        energyMoment coordinate p now (stepVelocity h old now) bond =
          h * energyCurrent coordinate p now (centeredVelocity h old now next) bond +
            centeredMomentDefect coordinate p h old now next bond := by
  intro Site Edge Block _ _ _ coordinate p h hh old now bond
  exact StressEnergy.centered_energy_moment_balance coordinate p h hh old now bond

public theorem problem_bond_projection :
    ∀ {Site : Type} (g : C19Lattice Site) (q v : State Site)
      (e : C19Edge Site),
      (∑ a : Fin 3, (c19Coord a e.2 : ℝ) * directedEnergyFlux g q v e a) =
        directedBondPower g q v e := by
  intro Site g q v e
  exact StressEnergy.directedEnergyFlux_projection g q v e
