/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.GlobalConservation

/-! First-moment balance identities for finite sites. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! ### Discrete translation/first-moment balance

The coordinate `position` is an observer-supplied readout of the finite lattice
sites.  It is not a new native field.  The theorem below is the exact discrete
analogue of the first spatial moment of a continuity equation.  It is the
strongest translation statement available without asserting a continuum
stress-energy tensor or a physical ruler calibration. -/

/-- The first moment of the site charge with respect to a prescribed scalar position. -/
def chargeMoment (position charge : Site → ℝ) : ℝ :=
  ∑ site, position site * charge site

/-- The directed current moment that weights each edge by its target minus source position. -/
def positionBondMoment (geometry : C19Lattice Site) (state : State Site)
    (position : Site → ℝ) : ℝ :=
  ∑ edge : C19Edge Site,
    (position (c19Bond geometry edge).target -
      position (c19Bond geometry edge).source) *
      c19BondCurrent geometry state edge

theorem weighted_sourceFlux_eq_source_moment
    (geometry : C19Lattice Site) (state : State Site)
    (position : Site → ℝ) :
    (∑ site : Site, position site * sourceFlux geometry state site) =
      ∑ edge : C19Edge Site,
        position (c19Bond geometry edge).source *
          c19BondCurrent geometry state edge := by
  exact sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).source)
    position

theorem weighted_targetFlux_eq_target_moment
    (geometry : C19Lattice Site) (state : State Site)
    (position : Site → ℝ) :
    (∑ site : Site, position site * targetFlux geometry state site) =
      ∑ edge : C19Edge Site,
        position (c19Bond geometry edge).target *
          c19BondCurrent geometry state edge := by
  exact sum_weighted_endpointFlux geometry state (fun edge => (c19Bond geometry edge).target)
    position

theorem weighted_divergence_eq_neg_positionBondMoment
    (geometry : C19Lattice Site) (state : State Site)
    (position : Site → ℝ) :
    (∑ site : Site, position site * divergence geometry state site) =
    -positionBondMoment geometry state position := by
  unfold divergence positionBondMoment
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,
    weighted_sourceFlux_eq_source_moment,
    weighted_targetFlux_eq_target_moment]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro edge hedge
  ring

theorem charge_moment_update_balance
    (geometry : C19Lattice Site) (state : State Site)
    (position charge : Site → ℝ) (h : ℝ) :
    chargeMoment position (chargeUpdate geometry state h charge) -
      chargeMoment position charge =
      h * positionBondMoment geometry state position := by
  unfold chargeMoment chargeUpdate
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hweighted :
      (∑ site : Site, position site * divergence geometry state site) =
        -positionBondMoment geometry state position :=
    weighted_divergence_eq_neg_positionBondMoment geometry state position
  have hscale :
      (∑ x, position x * (h * divergence geometry state x)) =
        h * (∑ x, position x * divergence geometry state x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  calc
    (∑ x, position x * charge x -
        ∑ x, position x * (h * divergence geometry state x)) -
        ∑ x, position x * charge x =
      -h * (∑ x, position x * divergence geometry state x) := by
        rw [hscale]
        ring
    _ = h * positionBondMoment geometry state position := by rw [hweighted]; ring

end
end LeanNoether
