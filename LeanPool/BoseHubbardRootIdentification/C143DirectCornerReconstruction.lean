/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143UncappedReconstruction

/-! Reconstruction requires the capped jet only at a cutoff no smaller than
the word length, which is enough for the accepted recipes. -/

@[expose] public section

open Filter
open scoped Topology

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

/-- The exact positive corner limits for the available finite recipe cutoff. -/
def PhysicalCornerLimits (F : SignalFamily V) (G : SimpleGraph (Option V))
    (J U : ℝ) : Prop :=
  ∀ Q B (w : Word) useP, 0 < B → w.length ≤ Q →
    Tendsto (rectangularDifference (F G B w useP)) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalJet Q G J U w (finiteReadout (V := V) Q B useP)))

/-- Positive-duration corner limits suffice for the exact common normalizer
and target recipe, and hence for rooted identification. -/
theorem rootedIso_of_physicalCornerLimits
    (F : SignalFamily V) (G G' : SimpleGraph (Option V))
    (hConn : G.Connected) (hConn' : G'.Connected) (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hG : PhysicalCornerLimits F G J U) (hG' : PhysicalCornerLimits F G' J U)
    (hEqual : ∀ B, 0 < B → ∀ (w : Word) useP x, (∀ i, 0 ≤ x i) →
      F G B w useP x = F G' B w useP x) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') := by
  have hData (P : Recipe) : PhysicalRecipeDataEq G G' J U P := by
    intro t ht
    let Q := aDegree P + 10
    have hLen := recipeWords_length (J : ℂ) (U : ℂ) P t ht
    have hQ : 0 < Q := by dsimp [Q]; omega
    have hCap : t.2.length ≤ Q := by dsimp [Q]; omega
    have hJet (useP : Bool) : physicalJet Q G J U t.2 (finiteReadout (V := V) Q Q useP) =
        physicalJet Q G' J U t.2 (finiteReadout (V := V) Q Q useP) :=
      jet_eq_of_equal_observations _ _ (hEqual Q hQ t.2 useP)
        (hG Q Q t.2 useP hQ hCap) (hG' Q Q t.2 useP hQ hCap)
    exact ⟨by simpa only [finiteReadout, Bool.false_eq_true, ite_false] using hJet false,
      by simpa only [finiteReadout, ite_true] using hJet true⟩
  have hMoments (k : Fin (Fintype.card V)) : PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val) := hData _
  have hTargets (T : SimpleGraph (Option (Fin (Fintype.card V)))) :
      PhysicalRecipeDataEq G G' J U
        (targetPhiRecipe T J U (collectiveRecipe (Fintype.card V) J U (actualNormalizer G))) :=
    hData _
  exact connected_all_target_physical_data_rooted_iso G G' hConn hConn' J U hJ hU
    hMoments hTargets

end AbPhLean.C143UncappedReconstruction
