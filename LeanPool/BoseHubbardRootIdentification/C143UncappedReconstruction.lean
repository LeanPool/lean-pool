/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143MarkedPhysicalCorner
public import LeanPool.BoseHubbardRootIdentification.C143FinitePhysicalRootedIso

/-! Rooted reconstruction from both uncapped quadratures under the marked cutoff estimate. -/

@[expose] public section

open Filter
open scoped Topology

noncomputable section
namespace AbPhLean.C143UncappedReconstruction

open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualTargetWitness
open AbPhLean.C143ActualFiniteFock
open AbPhLean.C143ActualFiniteFockCutoff
open AbPhLean.C143ActualFiniteFockJets
open AbPhLean.C143PhysicalTargetData
open AbPhLean.C143FinitePhysicalRootedIso
open C143MarkedCutoffTransfer

variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Both printed observations for the cutoff and chronological setting word. -/
abbrev SignalFamily (V : Type*) :=
  SimpleGraph (Option V) → ℕ → (w : Word) → Bool → (Fin w.length → ℝ) → ℂ

/-- False selects the in-phase readout and true selects the second quadrature. -/
def finiteReadout (Q B : ℕ) (useP : Bool) : Mat V Q :=
  if useP then pMatrix Q B else qMatrix Q B

/-- The marked cutoff estimate at all Boolean corners of the chosen word. -/
def MarkedCornerBound (F : SignalFamily V) (G : SimpleGraph (Option V))
    (J U : ℝ) : Prop :=
  ∀ Q B (w : Word) useP, 0 < B → w.length ≤ 2 * Q →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b,
      ‖F G B w useP (corner h b) -
        signal Q G J U w (finiteReadout (V := V) Q B useP)
          (fun i => J * corner h b i)‖ ≤ markedBound Q B (a * h)

/-- Equality of the uncapped observations determines the physical finite jet
of each of the two quadratures once the marked cutoff estimate is supplied. -/
theorem physicalJet_eq_of_uncapped_observations
    (F : SignalFamily V) (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J)
    (hG : MarkedCornerBound F G J U) (hG' : MarkedCornerBound F G' J U)
    (Q B : ℕ) (w : Word) (useP : Bool) (hB : 0 < B) (hCap : w.length ≤ 2 * Q)
    (hEqual : ∀ x, (∀ i, 0 ≤ x i) → F G B w useP x = F G' B w useP x) :
    physicalJet Q G J U w (finiteReadout (V := V) Q B useP) =
      physicalJet Q G' J U w (finiteReadout (V := V) Q B useP) := by
  obtain ⟨a, ha, hM⟩ := hG Q B w useP hB hCap
  obtain ⟨a', ha', hM'⟩ := hG' Q B w useP hB hCap
  let A : Mat V Q := finiteReadout Q B useP
  have hL : Tendsto (rectangularDifference (F G B w useP)) (𝓝[>] (0 : ℝ))
      (𝓝 ((J : ℂ) ^ w.length * jetRight Q G J U w A)) :=
    uncappedCorner_tendsto_of_marked_bound Q B G J U w A _ hCap ha hM
  have hR : Tendsto (rectangularDifference (F G' B w useP)) (𝓝[>] (0 : ℝ))
      (𝓝 ((J : ℂ) ^ w.length * jetRight Q G' J U w A)) :=
    uncappedCorner_tendsto_of_marked_bound Q B G' J U w A _ hCap ha' hM'
  rw [physicalJet_scaling Q G J U hJ, physicalJet_scaling Q G' J U hJ]
  exact jet_eq_of_equal_observations _ _ hEqual hL hR

/-- The accepted moment and target recipes can read the uncapped data once
the marked cutoff estimate holds. -/
theorem recipe_data_of_uncapped_observations
    (F : SignalFamily V) (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J)
    (hG : MarkedCornerBound F G J U) (hG' : MarkedCornerBound F G' J U)
    (hEqual : ∀ B, 0 < B → ∀ (w : Word) useP x, (∀ i, 0 ≤ x i) →
      F G B w useP x = F G' B w useP x) (P : Recipe) :
    PhysicalRecipeDataEq G G' J U P := by
  intro t ht
  let Q := aDegree P + 10
  have hLen := recipeWords_length (J : ℂ) (U : ℂ) P t ht
  have hCap : t.2.length ≤ 2 * Q := by dsimp [Q]; omega
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hq := physicalJet_eq_of_uncapped_observations F G G' J U hJ hG hG'
    Q Q t.2 false hQ hCap (hEqual Q hQ t.2 false)
  have hp := physicalJet_eq_of_uncapped_observations F G G' J U hJ hG hG'
    Q Q t.2 true hQ hCap (hEqual Q hQ t.2 true)
  exact ⟨by simpa only [finiteReadout, Bool.false_eq_true, ite_false] using hq,
    by simpa only [finiteReadout, ite_true] using hp⟩

/-- The exact conditional reconstruction at the known common finite order. -/
theorem rootedIso_of_uncapped_observations
    (F : SignalFamily V) (G G' : SimpleGraph (Option V))
    (hConn : G.Connected) (hConn' : G'.Connected) (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hG : MarkedCornerBound F G J U) (hG' : MarkedCornerBound F G' J U)
    (hEqual : ∀ B, 0 < B → ∀ (w : Word) useP x, (∀ i, 0 ≤ x i) →
      F G B w useP x = F G' B w useP x) :
    Nonempty (AbPhLean.C143ActualTargetCounting.RootedIso G G') := by
  have hData (P : Recipe) : PhysicalRecipeDataEq G G' J U P :=
    recipe_data_of_uncapped_observations F G G' J U hJ hG hG' hEqual P
  have hMoments (k : Fin (Fintype.card V)) : PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val) := hData _
  have hTargets (T : SimpleGraph (Option (Fin (Fintype.card V)))) :
      PhysicalRecipeDataEq G G' J U
        (targetPhiRecipe T J U (collectiveRecipe (Fintype.card V) J U (actualNormalizer G))) :=
    hData _
  exact connected_all_target_physical_data_rooted_iso G G' hConn hConn' J U hJ hU
    hMoments hTargets

end AbPhLean.C143UncappedReconstruction
