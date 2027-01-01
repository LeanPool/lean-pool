/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19StressEnergy.SpatialFlux
public import LeanPool.C19StressEnergy.C19Path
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
        (energyCurrent coordinate p q v bond) 0 :=
  StressEnergy.energyMoment_hasDerivAt

public theorem problem_centered_balance :
    ∀ {Site Edge Block : Type} [Fintype Site] [Fintype Edge] [Fintype Block]
      (coordinate : Block → ℝ) (p : Partition Site Block) (h : ℝ) (_hh : h ≠ 0)
      (old now : State Site) (bond : Edge → Bond Site),
      let next := LeanGauge.advance h bond old now
      energyMoment coordinate p next (stepVelocity h now next) bond -
        energyMoment coordinate p now (stepVelocity h old now) bond =
          h * energyCurrent coordinate p now (centeredVelocity h old now next) bond +
            centeredMomentDefect coordinate p h old now next bond :=
  StressEnergy.centered_energy_moment_balance

public theorem problem_bond_projection :
    ∀ {Site : Type} (g : C19Lattice Site) (q v : State Site)
      (e : C19Edge Site),
      (∑ a : Fin 3, (c19Coord a e.2 : ℝ) * directedEnergyFlux g q v e a) =
        directedBondPower g q v e :=
  StressEnergy.directedEnergyFlux_projection

public theorem problem_parallel_flux_unique :
    ∀ (n : C19Neighbor) (P coeff : ℝ),
      (∑ a : Fin 3, (c19Coord a n : ℝ) *
        (coeff * (c19Coord a n : ℝ))) = P →
      coeff = P / directionLengthSq n :=
  StressEnergy.parallel_flux_unique

public theorem problem_finite_domain :
    ∀ {Site : Type} [Fintype Site] (g : C19Lattice Site) (h : ℝ)
      (n : ℕ) (region : Site → Prop)
      {old now old' now' : State Site},
      agreesOn (c19IteratedHalo g n region) old old' →
      agreesOn (c19IteratedHalo g n region) now now' →
      agreesOn region (nativeRunPair h (c19Bond g) old now n).1
        (nativeRunPair h (c19Bond g) old' now' n).1 ∧
      agreesOn region (nativeRunPair h (c19Bond g) old now n).2
        (nativeRunPair h (c19Bond g) old' now' n).2 :=
  StressEnergy.c19_pair_finite_domain

public theorem problem_energy_domain :
    ∀ {Site : Type} [Fintype Site]
      (g : C19Lattice Site) (h : ℝ) (region : Finset Site) (n : ℕ)
      {old now old' now' : State Site},
      agreesOn (c19IteratedHalo g n (c19Halo g (· ∈ region))) old old' →
      agreesOn (c19IteratedHalo g n (c19Halo g (· ∈ region))) now now' →
      measuredRegionEnergy h (c19Bond g) region
          (nativeRunPair h (c19Bond g) old now n) =
        measuredRegionEnergy h (c19Bond g) region
          (nativeRunPair h (c19Bond g) old' now' n) :=
  StressEnergy.c19_energy_finite_domain

public theorem problem_bounded_path :
    ∀ {Site : Type} (g : C19Lattice Site)
      (region : Site → Prop) (n : ℕ) (i : Site),
      c19IteratedHalo g n region i →
      ∃ path : List (Option C19Neighbor),
        path.length = n ∧ region (c19WalkOptions g i path) ∧
        (∀ axis : Fin 3,
          |pathCoord (activeDirections path) axis| ≤ (n : ℤ)) ∧
        pathL1 (activeDirections path) ≤ 2 * (n : ℤ) :=
  StressEnergy.c19_cone_has_bounded_path
