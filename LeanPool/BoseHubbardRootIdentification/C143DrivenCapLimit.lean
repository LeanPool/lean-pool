/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenPropagator
public import LeanPool.BoseHubbardRootIdentification.C143PoolPhysicalCap

/-! Propagator limits of the literal occupation cap. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped LinearPMap

namespace AbPhLean.C143DrivenDomain

open C143OccupationHilbert

variable {V : Type*} [Fintype V]

/-- Schrödinger evolution for the lifted cap (B10) on the common Hilbert space. -/
abbrev cappedSettingPropagator (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) (t : ℝ) :
    Hilbert V ≃ₗᵢ[ℂ] Hilbert V :=
  C143Pool.cappedPhysicalPropagator G J U Q β t

/-- The actual capped evolution at zero time is the identity. -/
theorem cappedSettingPropagator_zero (G : SimpleGraph (Option V)) (J U : ℝ)
    (Q : ℕ) (β : ℂ) (ψ : Hilbert V) : cappedSettingPropagator G J U Q β 0 ψ = ψ :=
  (C143Pool.StoneAdapter.ofSelfAdjoint (cappedHamiltonian_selfAdjoint G J U Q β)).schrodinger_zero ψ

/-- The lifted cap group has the signed derivative on the domain of its literal Hamiltonian. -/
theorem hasDerivAt_cappedSettingPropagator (G : SimpleGraph (Option V)) (J U : ℝ)
    (Q : ℕ) (β : ℂ) (ψ : (cappedHamiltonian G J U Q β).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cappedSettingPropagator G J U Q β s (ψ : Hilbert V))
      ((-Complex.I) • cappedSettingPropagator G J U Q β t (cappedHamiltonian G J U Q β ψ)) t :=
  (C143Pool.StoneAdapter.ofSelfAdjoint
    (cappedHamiltonian_selfAdjoint G J U Q β)).hasDerivAt_schrodinger ψ t

/-- The lifted cap dynamics converge strongly to the actual Schrödinger dynamics,
uniformly in every bounded time interval. -/
theorem cappedSettingPropagator_tendsto (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (β : ℂ) (y : Hilbert V) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun q t => cappedSettingPropagator G J U q β t y)
      (fun t => settingPropagator G J U hJ hU β t y) atTop (Set.Icc (-T) T) :=
  C143Pool.cappedPhysicalPropagator_tendsto_uniformly G J U hJ hU β y hT

end AbPhLean.C143DrivenDomain
