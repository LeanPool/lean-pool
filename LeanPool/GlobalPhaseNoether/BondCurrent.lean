/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.PhaseCharge

/-! Bond-current identities induced by the finite action. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! C19 bond currents built from the two native fields. -/

/-- The inner product of the two native fields at a site, used as the bond's endpoint signal. -/
def siteSignal (state : State Site) (site : Site) : ℂ :=
  inner (state.psi site) (state.chi site)

/-- The bond-weighted phase pairing of the source signal with the target signal. -/
def c19BondCurrent (geometry : C19Lattice Site)
    (state : State Site) (edge : C19Edge Site) : ℝ :=
  phaseCurrent (c19Bond geometry edge).weight
    (fun _ : Unit => siteSignal state (c19Bond geometry edge).source)
    (fun _ : Unit => siteSignal state (c19Bond geometry edge).target)

omit [Fintype Site] in
theorem c19BondCurrent_expanded (geometry : C19Lattice Site)
    (state : State Site) (edge : C19Edge Site) :
    c19BondCurrent geometry state edge =
      (c19Bond geometry edge).weight *
        phasePair
          (fun _ : Unit => siteSignal state (c19Bond geometry edge).source)
          (fun _ : Unit => siteSignal state (c19Bond geometry edge).target) := by
  rfl

omit [Fintype Site] in
theorem c19BondCurrent_reverse (geometry : C19Lattice Site)
    (state : State Site) (edge : C19Edge Site) :
    c19BondCurrent geometry state (reverseC19Edge geometry edge) =
      -c19BondCurrent geometry state edge := by
  unfold c19BondCurrent
  rw [c19_reverse_bond_source, c19_reverse_bond_target,
    c19_reverse_bond_weight]
  rw [phaseCurrent_swap]

/-- The sum of directed bond currents over edges with the given site as their source. -/
def sourceFlux (geometry : C19Lattice Site) (state : State Site)
    (site : Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).source = site then
        c19BondCurrent geometry state edge else 0

/-- The sum of directed bond currents over edges with the given site as their target. -/
def targetFlux (geometry : C19Lattice Site) (state : State Site)
    (site : Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).target = site then
        c19BondCurrent geometry state edge else 0

/-- The signed current leaving a site, given by its source flux minus its target flux. -/
def divergence (geometry : C19Lattice Site) (state : State Site)
    (site : Site) : ℝ :=
  sourceFlux geometry state site - targetFlux geometry state site

theorem divergence_eq_source_minus_target
    (geometry : C19Lattice Site) (state : State Site) (site : Site) :
    divergence geometry state site =
      sourceFlux geometry state site - targetFlux geometry state site := by
  rfl

/-- The site contribution to the charge balance, defined as the negative current divergence. -/
def localChargeRate (geometry : C19Lattice Site) (state : State Site)
    (site : Site) : ℝ := -divergence geometry state site

theorem localChargeRate_is_negative_divergence
    (geometry : C19Lattice Site) (state : State Site) (site : Site) :
    localChargeRate geometry state site + divergence geometry state site = 0 := by
  unfold localChargeRate
  ring

theorem localChargeRate_source_target_split
    (geometry : C19Lattice Site) (state : State Site) (site : Site) :
    localChargeRate geometry state site =
      targetFlux geometry state site - sourceFlux geometry state site := by
  unfold localChargeRate divergence
  ring

/-- A region specified by membership in a set of lattice sites. -/
abbrev finiteRegion (Site : Type) := Set Site

/-- The directed current summed over edges from inside the region to outside it. -/
def boundaryCurrent (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).source ∈ inside ∧
          (c19Bond geometry edge).target ∉ inside then
        c19BondCurrent geometry state edge else 0

/-- The total charge rate from the local balance at each site in the region. -/
def regionChargeRate (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ site : Site, if site ∈ inside then localChargeRate geometry state site else 0

/-- The current sum over directed edges whose two endpoints are inside the region. -/
def regionInternalCancellation (geometry : C19Lattice Site)
    (state : State Site) (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).source ∈ inside ∧
          (c19Bond geometry edge).target ∈ inside then
        c19BondCurrent geometry state edge else 0

omit [Fintype Site] in
theorem c19_current_weight_positive (geometry : C19Lattice Site)
    (edge : C19Edge Site) : 0 < (c19Bond geometry edge).weight :=
  c19_bond_weight_positive geometry edge

omit [Fintype Site] in
theorem c19_current_reverse_pair
    (geometry : C19Lattice Site) (state : State Site) (edge : C19Edge Site) :
    c19BondCurrent geometry state edge +
      c19BondCurrent geometry state (reverseC19Edge geometry edge) = 0 := by
  rw [c19BondCurrent_reverse]
  ring

end
end LeanNoether
