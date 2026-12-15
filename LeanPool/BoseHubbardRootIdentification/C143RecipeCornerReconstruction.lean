/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DirectCornerReconstruction

/-! Only the accepted finite recipe word lists are required for identification. -/

@[expose] public section

noncomputable section
namespace AbPhLean.C143UncappedReconstruction

open AbPhLean.C143ActualPermittedAdjointWords AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualGeneratedLie AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer AbPhLean.C143ActualTargetWitness
open AbPhLean.C143ActualFiniteFock AbPhLean.C143ActualFiniteFockCutoff
open AbPhLean.C143PhysicalTargetData AbPhLean.C143FinitePhysicalRootedIso
open C143MarkedCutoffTransfer

variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Equality of both signal functions for exactly the finite words of a recipe. -/
def RecipeSignalEq (F : SignalFamily V) (G G' : SimpleGraph (Option V))
    (J U : ℝ) (P : Recipe) : Prop :=
  let B := aDegree P + 10
  ∀ term ∈ recipeWords (J : ℂ) (U : ℂ) P, ∀ useP durations,
    (∀ i, 0 ≤ durations i) →
      F G B term.2 useP durations = F G' B term.2 useP durations

private theorem finite_data_of_recipe_signals (F : SignalFamily V)
    (G G' : SimpleGraph (Option V)) (J U : ℝ)
    (hG : PhysicalCornerLimits F G J U) (hG' : PhysicalCornerLimits F G' J U)
    (P : Recipe) (hEqual : RecipeSignalEq F G G' J U P) :
    PhysicalRecipeDataEq G G' J U P := by
  intro term ht
  let Q := aDegree P + 10
  have hLen := recipeWords_length (J : ℂ) (U : ℂ) P term ht
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hCap : term.2.length ≤ Q := by dsimp [Q]; omega
  have hJet (useP : Bool) :
      physicalJet Q G J U term.2 (finiteReadout (V := V) Q Q useP) =
        physicalJet Q G' J U term.2 (finiteReadout (V := V) Q Q useP) :=
    jet_eq_of_equal_observations _ _ (hEqual term ht useP)
      (hG Q Q term.2 useP hQ hCap) (hG' Q Q term.2 useP hQ hCap)
  exact ⟨by simpa only [finiteReadout, Bool.false_eq_true, ite_false] using hJet false,
    by simpa only [finiteReadout, ite_true] using hJet true⟩

/-- The common moment prefix and the selected target suffix suffice for
the printed rooted identification. -/
theorem rootedIso_of_recipe_signals (F : SignalFamily V)
    (G G' : SimpleGraph (Option V)) (hConn : G.Connected) (hConn' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hG : PhysicalCornerLimits F G J U) (hG' : PhysicalCornerLimits F G' J U)
    (hPrefix : ∀ k : Fin (Fintype.card V),
      RecipeSignalEq F G G' J U (actualMomentRecipe (Fintype.card V) J U k.val))
    (hTarget : RecipeSignalEq F G G' J U
      (targetPhiRecipe (labelledHost G) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)))) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') := by
  have hm (k : Fin (Fintype.card V)) : PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val) :=
    finite_data_of_recipe_signals F G G' J U hG hG' _ (hPrefix k)
  have ht : PhysicalRecipeDataEq G G' J U
      (targetPhiRecipe (labelledHost G) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G))) :=
    finite_data_of_recipe_signals F G G' J U hG hG' _ hTarget
  exact connected_physical_data_rooted_iso G G' hConn hConn' J U hJ hU hm ht

end AbPhLean.C143UncappedReconstruction
