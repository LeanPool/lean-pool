/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143TaylorObservation
public import LeanPool.BoseHubbardRootIdentification.C143RecipeCornerReconstruction
public import LeanPool.BoseHubbardRootIdentification.C143PhysicalTaylorWord
public import LeanPool.BoseHubbardRootIdentification.C143RealReadout

/-! C143 v0.3 Theorem 1, with the literal uncapped dynamics and finite recipe data. -/

@[expose] public section

open scoped InnerProductSpace

noncomputable section
namespace AbPhLean.C143TheoremOne

open C143OccupationHilbert C143ActualPermittedAdjointWords
open C143PhysicalHistory C143UncappedReconstruction C143Readout
open C143ActualOddMoments C143ActualCommonNormalizer C143ActualTargetWitness
open C143FinitePhysicalRootedIso

variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The real measured value in the common signal type. -/
def measuredSignal (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) : SignalFamily V :=
  fun G B w useP t => ((literalSignal J U hJ hU G B w useP t).re : ℂ)

private theorem measuredSignal_eq_literal (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) :
    measuredSignal (V := V) J U hJ hU = literalSignal J U hJ hU := by
  funext G B w useP t
  let x := state G J U hJ hU (history w t) vacuum
  have h := quadrature_expectation_eq_ofReal B x
  cases useP
  · simpa only [measuredSignal, literalSignal, rootReadout, Bool.false_eq_true, ite_false]
      using h.1.symm
  · simpa only [measuredSignal, literalSignal, rootReadout, ite_true] using h.2.symm

private theorem literal_cornerLimits (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U) :
    PhysicalCornerLimits (literalSignal J U hJ.le hU) G J U := by
  apply physicalCornerLimits_of_vector_closeness G J U hJ hU
  intro Q w b hQ
  exact vacuum_state_sub_cappedState_corner G J U hJ.le hU Q w hQ b

/-- At a common known finite order, the real two-quadrature signals on the
finite moment and target recipe lists determine the rooted graph. -/
theorem rootedIso_of_finite_recipe_observations
    (G G' : SimpleGraph (Option V)) (hConn : G.Connected) (hConn' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hPrefix : ∀ k : Fin (Fintype.card V),
      RecipeSignalEq (measuredSignal J U hJ.le hU) G G' J U
        (actualMomentRecipe (Fintype.card V) J U k.val))
    (hTarget : RecipeSignalEq (measuredSignal J U hJ.le hU) G G' J U
      (targetPhiRecipe (labelledHost G) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)))) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') := by
  rw [measuredSignal_eq_literal] at hPrefix hTarget
  exact rootedIso_of_recipe_signals (literalSignal J U hJ.le hU) G G' hConn hConn' J U hJ hU
    (literal_cornerLimits G J U hJ hU) (literal_cornerLimits G' J U hJ hU) hPrefix hTarget

/-- Equality of the two measured root signals for all nonnegative coherent
histories implies rooted isomorphism. -/
theorem rootedIso_of_equal_observations
    (G G' : SimpleGraph (Option V)) (hConn : G.Connected) (hConn' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hEqual : ∀ B, 0 < B → ∀ (w : Word) useP t, (∀ i, 0 ≤ t i) →
      measuredSignal J U hJ.le hU G B w useP t = measuredSignal J U hJ.le hU G' B w useP t) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') := by
  apply rootedIso_of_finite_recipe_observations G G' hConn hConn' J U hJ hU
  · intro k term _ useP t ht
    apply hEqual _ (by omega) term.2 useP t ht
  · intro term _ useP t ht
    apply hEqual _ (by omega) term.2 useP t ht

end AbPhLean.C143TheoremOne
