/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenCapLimit
public import LeanPool.BoseHubbardRootIdentification.C143ActualPermittedAdjointWords

/-! The actual chronological finite switches on the common occupation Hilbert space. -/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section
namespace AbPhLean.C143PhysicalHistory

open C143OccupationHilbert C143UncappedLadderCore C143DrivenDomain
open C143ActualPermittedAdjointWords

variable {V : Type*} [Fintype V]

/-- The three amplitudes of the printed setting Hamiltonians. -/
def amplitude (J : ℝ) : Setting → ℂ
  | .k0 => 0
  | .k1 => J
  | .k2 => Complex.I * (J : ℂ)

/-- The true occupation vacuum in the original completed Hilbert space. -/
def vacuum : Hilbert V :=
  embedCore (Finsupp.single (0 : Occupation V) (1 : ℂ))

/-- The letter and duration lists remain in the manuscript's chronological order. -/
def history (w : Word) (t : Fin w.length → ℝ) : List (Setting × ℝ) :=
  List.ofFn (fun i => (w.get i, t i))

/-- The actual uncapped state after a chronological switch list. -/
def state (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U)
    (schedule : List (Setting × ℝ)) (ψ : Hilbert V) : Hilbert V :=
  schedule.reverse.foldr
    (fun k x => settingPropagator G J U hJ hU (amplitude J k.1) k.2 x) ψ

/-- The lifted capped evolution on the same initial vector. -/
def cappedState (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ)
    (schedule : List (Setting × ℝ)) (ψ : Hilbert V) : Hilbert V :=
  schedule.reverse.foldr
    (fun k x => cappedSettingPropagator G J U Q (amplitude J k.1) k.2 x) ψ

/-- The cap limit transfers through every fixed finite chronological history. -/
theorem cappedState_tendsto (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J)
    (hU : 0 < U) (schedule : List (Setting × ℝ)) (ψ : Hilbert V) :
    Tendsto (fun Q => cappedState G J U Q schedule ψ) atTop
      (𝓝 (state G J U hJ hU schedule ψ)) := by
  exact C143Pool.tendsto_finite_unitary_product schedule.reverse
    (fun k => settingPropagator G J U hJ hU (amplitude J k.1) k.2)
    (fun Q k => cappedSettingPropagator G J U Q (amplitude J k.1) k.2)
    (fun k x => (cappedSettingPropagator_tendsto G J U hJ hU (amplitude J k.1) x
      (abs_nonneg k.2)).tendsto_at ⟨neg_abs_le k.2, le_abs_self k.2⟩) ψ

/-- The limit also preserves every bounded readout on the completed space. -/
theorem cappedExpectation_tendsto (G : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 ≤ J)
    (hU : 0 < U) (schedule : List (Setting × ℝ)) (ψ : Hilbert V)
    (O : Hilbert V →L[ℂ] Hilbert V) :
    Tendsto (fun Q => ⟪cappedState G J U Q schedule ψ, O (cappedState G J U Q schedule ψ)⟫_ℂ)
      atTop (𝓝 ⟪state G J U hJ hU schedule ψ, O (state G J U hJ hU schedule ψ)⟫_ℂ) := by
  have h := cappedState_tendsto G J U hJ hU schedule ψ
  exact h.inner ((O.continuous.tendsto _).comp h)

end AbPhLean.C143PhysicalHistory
