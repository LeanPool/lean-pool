module

public import LeanPool.GlobalPhaseNoether.MomentumBalance

/-! Boundary-flux bookkeeping for finite bond collections. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! Finite-region balance notation.  A boundary theorem is stated in terms of
the directed C19 current and does not introduce an external force. -/

def incidence (inside : finiteRegion Site) (geometry : C19Lattice Site)
    (edge : C19Edge Site) : ℝ :=
  by
    classical
    exact (if (c19Bond geometry edge).source ∈ inside then 1 else 0) -
      (if (c19Bond geometry edge).target ∈ inside then 1 else 0)

def regionFlux (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      incidence inside geometry edge * c19BondCurrent geometry state edge

def outgoingFlux (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).source ∈ inside ∧
          (c19Bond geometry edge).target ∉ inside then
        c19BondCurrent geometry state edge else 0

def incomingFlux (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      if (c19Bond geometry edge).source ∉ inside ∧
          (c19Bond geometry edge).target ∈ inside then
        c19BondCurrent geometry state edge else 0

theorem regionFlux_eq_outgoing_minus_incoming
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    regionFlux geometry state inside =
      outgoingFlux geometry state inside - incomingFlux geometry state inside := by
  classical
  unfold regionFlux outgoingFlux incomingFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro edge hedge
  unfold incidence
  by_cases hs : (c19Bond geometry edge).source ∈ inside <;>
    by_cases ht : (c19Bond geometry edge).target ∈ inside <;>
      simp [hs, ht]

theorem boundaryCurrent_eq_outgoing
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    boundaryCurrent geometry state inside = outgoingFlux geometry state inside := by
  rfl

def netRegionChargeRate (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ site : Site, if site ∈ inside then localChargeRate geometry state site else 0

theorem netRegionChargeRate_eq_regionChargeRate
    (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) :
    netRegionChargeRate geometry state inside =
      regionChargeRate geometry state inside := by
  rfl

theorem empty_region_has_zero_flux
    (geometry : C19Lattice Site) (state : State Site) :
    regionFlux geometry state (∅ : finiteRegion Site) = 0 := by
  classical
  unfold regionFlux incidence
  simp

theorem full_region_has_zero_flux
    (geometry : C19Lattice Site) (state : State Site) :
    regionFlux geometry state (Set.univ : finiteRegion Site) = 0 := by
  classical
  unfold regionFlux incidence
  simp

end
end LeanNoether

