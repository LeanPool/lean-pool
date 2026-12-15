/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143LiteralObservation
public import LeanPool.BoseHubbardRootIdentification.C143DirectCornerReconstruction
public import LeanPool.BoseHubbardRootIdentification.C143CornerCloseness

/-! Transfer of a shared finite-order vector expansion to the literal root observations. -/

@[expose] public section

open Filter Topology Asymptotics
open scoped InnerProductSpace

noncomputable section
namespace AbPhLean.C143PhysicalHistory

open C143OccupationHilbert C143ActualPermittedAdjointWords
open C143ActualFiniteFockJets C143ActualFiniteFock
open C143PhysicalTargetData C143UncappedReconstruction
open C143MarkedCutoffTransfer

variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

private theorem foldr_norm {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : K → H ≃ₗᵢ[ℂ] H) (schedule : List K) (ψ : H) :
    ‖schedule.foldr (fun k x => U k x) ψ‖ = ‖ψ‖ := by
  induction schedule with
  | nil => rfl
  | cons k rest ih => rw [List.foldr_cons, LinearIsometryEquiv.norm_map, ih]

/-- At every Boolean corner the two state vectors have matching coefficients
through the word length, expressed as a little-o error after subtraction. -/
def VectorCornerCloseness (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) : Prop :=
  ∀ Q (w : Word) (b : Fin w.length → Bool), w.length ≤ Q →
    (fun h =>
      state G J U hJ hU (history w (corner h b)) vacuum -
        cappedState G J U Q (history w (corner h b)) vacuum)
      =o[𝓝[>] 0] fun h => h ^ w.length

/-- The vector error controls both literal scalar corner limits. -/
theorem physicalCornerLimits_of_vector_closeness (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hClose : VectorCornerCloseness G J U hJ.le hU) :
    PhysicalCornerLimits (literalSignal J U hJ.le hU) G J U := by
  intro Q B w useP _ hCap
  let F := literalSignal J U hJ.le hU G B w useP
  let A : Mat V Q := finiteReadout Q B useP
  let Gcap : (Fin w.length → ℝ) → ℂ := fun t => signal Q G J U w A (fun i => J * t i)
  have hAtCorner (b : Fin w.length → Bool) :
      (fun h => F (corner h b) - Gcap (corner h b))
        =o[𝓝[>] 0] fun h => h ^ w.length := by
    let x (h : ℝ) := state G J U hJ.le hU (history w (corner h b)) vacuum
    let y (h : ℝ) := cappedState G J U Q (history w (corner h b)) vacuum
    have hx (h : ℝ) : ‖x h‖ ≤ ‖(vacuum : Hilbert V)‖ :=
      (foldr_norm _ _ _).le
    have hy (h : ℝ) : ‖y h‖ ≤ ‖(vacuum : Hilbert V)‖ :=
      (foldr_norm _ _ _).le
    have hScalar := expectation_sub_isLittleO (rootReadout B useP) x y hx hy (hClose Q w b hCap)
    convert hScalar using 1
    funext h
    change ⟪x h, rootReadout B useP (x h)⟫_ℂ -
        signal Q G J U w A (fun i => J * corner h b i) =
      ⟪x h, rootReadout B useP (x h)⟫_ℂ - ⟪y h, rootReadout B useP (y h)⟫_ℂ
    rw [cappedObservation_eq_finite Q B G J U hJ w useP (corner h b)]
  have hDiff := tendsto_rectangle_sub_of_corner_littleO F Gcap hAtCorner
  have hFinite : Tendsto (rectangularDifference Gcap) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalJet Q G J U w A)) := by
    rw [physicalJet_scaling Q G J U hJ w A]
    exact finitePhysicalCorner_tendsto Q G J U w A
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hDiff.add hFinite

/-- The literal measured histories determine the rooted graph once the finite
vector coefficients have been matched on the same occupation model. -/
theorem rootedIso_of_literal_observations_and_vector_closeness
    (G G' : SimpleGraph (Option V)) (hConn : G.Connected) (hConn' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hClose : VectorCornerCloseness G J U hJ.le hU)
    (hClose' : VectorCornerCloseness G' J U hJ.le hU)
    (hEqual : ∀ B, 0 < B → ∀ (w : Word) useP x, (∀ i, 0 ≤ x i) →
      literalSignal J U hJ.le hU G B w useP x =
        literalSignal J U hJ.le hU G' B w useP x) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') :=
  rootedIso_of_physicalCornerLimits (literalSignal J U hJ.le hU) G G' hConn hConn' J U hJ hU
    (physicalCornerLimits_of_vector_closeness G J U hJ hU hClose)
    (physicalCornerLimits_of_vector_closeness G' J U hJ hU hClose') hEqual

end AbPhLean.C143PhysicalHistory
