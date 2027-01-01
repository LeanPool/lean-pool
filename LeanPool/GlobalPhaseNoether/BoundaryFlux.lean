/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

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

/-- A bond's boundary sign, equal to the source membership indicator minus the target indicator. -/
def incidence (inside : finiteRegion Site) (geometry : C19Lattice Site)
    (edge : C19Edge Site) : ℝ :=
  by
    classical
    exact (if (c19Bond geometry edge).source ∈ inside then 1 else 0) -
      (if (c19Bond geometry edge).target ∈ inside then 1 else 0)

/-- The net outward flux from a region, weighting each directed current by its boundary sign. -/
def regionFlux (geometry : C19Lattice Site) (state : State Site)
    (inside : finiteRegion Site) : ℝ :=
  by
    classical
    exact ∑ edge : C19Edge Site,
      incidence inside geometry edge * c19BondCurrent geometry state edge

/-- The directed current summed over edges from outside the region to inside it. -/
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
      boundaryCurrent geometry state inside - incomingFlux geometry state inside := by
  classical
  unfold regionFlux boundaryCurrent incomingFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro edge hedge
  unfold incidence
  by_cases hs : (c19Bond geometry edge).source ∈ inside <;>
    by_cases ht : (c19Bond geometry edge).target ∈ inside <;>
      simp [hs, ht]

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
