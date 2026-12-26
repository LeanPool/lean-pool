/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.NativeBalance

/-! Exact finite-step continuity identities. -/

@[expose] public section

namespace LeanNoether

open LeanDirac

variable {Site : Type} [Fintype Site]
noncomputable section

/-! Exact finite-step continuity is expressed as a definition plus an algebraic
identity.  The current itself is still the antisymmetric action readout. -/

/-- Subtract the step-scaled bond-current divergence from the charge at each site. -/
def chargeUpdate (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (charge : Site → ℝ) : Site → ℝ :=
  fun site => charge site - h * divergence geometry state site

theorem chargeUpdate_continuity
    (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (hh : h ≠ 0) (charge : Site → ℝ) (site : Site) :
    (chargeUpdate geometry state h charge site - charge site) / h +
      divergence geometry state site = 0 := by
  unfold chargeUpdate
  field_simp [hh]
  ring

theorem chargeUpdate_is_local
    (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (charge : Site → ℝ) (site : Site) :
    chargeUpdate geometry state h charge site =
      charge site - h * divergence geometry state site := by
  rfl

/-- The finite-difference charge rate at a site plus the bond-current divergence there. -/
def chargeRateResidual (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (charge chargeNext : Site → ℝ) (site : Site) : ℝ :=
  (chargeNext site - charge site) / h + divergence geometry state site

theorem chargeRateResidual_zero_of_update
    (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (hh : h ≠ 0) (charge : Site → ℝ) (site : Site) :
    chargeRateResidual geometry state h charge
      (chargeUpdate geometry state h charge) site = 0 := by
  unfold chargeRateResidual
  exact chargeUpdate_continuity geometry state h hh charge site

theorem chargeRateResidual_linear_in_next
    (geometry : C19Lattice Site) (state : State Site)
    (h : ℝ) (charge chargeNext : Site → ℝ) (a : ℝ) (site : Site) :
    chargeRateResidual geometry state h charge
        (fun i => chargeNext i + a) site =
      chargeRateResidual geometry state h charge chargeNext site + a / h := by
  unfold chargeRateResidual
  ring

theorem localChargeRate_is_the_update_source
    (geometry : C19Lattice Site) (state : State Site)
    (site : Site) :
    localChargeRate geometry state site =
      -divergence geometry state site := by
  rfl

end
end LeanNoether
