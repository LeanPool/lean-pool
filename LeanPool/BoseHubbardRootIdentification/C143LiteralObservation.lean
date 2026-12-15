/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143UncappedReconstruction
public import LeanPool.BoseHubbardRootIdentification.C143PhysicalHistoryMatrixReadout

/-! The two literal uncapped root measurements on completed occupation space. -/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section
namespace AbPhLean.C143PhysicalHistory

open C143OccupationHilbert C143ActualPermittedAdjointWords
open C143ActualFiniteFockJets C143Readout C143UncappedReconstruction

variable {V : Type*} [Fintype V]

/-- The two bounded root observations. -/
def rootReadout (B : ℕ) (useP : Bool) : Hilbert V →L[ℂ] Hilbert V :=
  if useP then pB B else qB B

/-- The two uncapped signals after a chronological physical history. -/
def literalSignal (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) : SignalFamily V :=
  fun G B w useP t =>
    let x := state G J U hJ hU (history w t) vacuum
    ⟪x, rootReadout B useP x⟫_ℂ

/-- Both common-space capped observations are the accepted finite matrix signals. -/
theorem cappedObservation_eq_finite (Q B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 < J) (w : Word) (useP : Bool) (t : Fin w.length → ℝ) :
    let x := cappedState G J U Q (history w t) vacuum
    ⟪x, rootReadout B useP x⟫_ℂ =
      signal Q G J U w (finiteReadout (V := V) Q B useP) (fun i => J * t i) := by
  have hs := cappedVacuumQuadratures_eq_signals Q B G J U (ne_of_gt hJ) w t
  cases useP
  · simpa only [rootReadout, finiteReadout, Bool.false_eq_true, ite_false] using hs.1
  · simpa only [rootReadout, finiteReadout, ite_true] using hs.2

/-- At fixed times, the finite matrix observations converge to the actual ones. -/
theorem finiteObservation_tendsto_literal (B : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 < J) (hU : 0 < U) (w : Word) (useP : Bool) (t : Fin w.length → ℝ) :
    Tendsto (fun Q => signal Q G J U w (finiteReadout (V := V) Q B useP) (fun i => J * t i))
      atTop (𝓝 (literalSignal J U hJ.le hU G B w useP t)) := by
  have h := cappedExpectation_tendsto G J U hJ.le hU (history w t) vacuum
    (rootReadout B useP)
  exact h.congr' (Eventually.of_forall (fun Q => cappedObservation_eq_finite Q B G J U hJ w useP t))

end AbPhLean.C143PhysicalHistory
