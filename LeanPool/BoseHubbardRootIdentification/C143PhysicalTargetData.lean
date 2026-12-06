/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualPositiveDurationJetsDraft
public import LeanPool.BoseHubbardRootIdentification.C143ActualTargetCounting

/-!
Finite actual physical data to the existing bounded-shell target count.

The data are equality of both actual real quadrature mixed right derivatives
for the SAME finite chronological word list, on the declared finite capped
hosts. Physical seconds are scaled by the common positive hopping J.
The readouts retain p = i/(2 sqrt B) (a_B^H-a_B). The common recipe, literal
reversal, factorial Pair and both Access orientations are retained explicitly.

Cutoffs aDegree P + 10 are sufficient and nonsharp. The target's accepted
Boolean laws remain restricted to the shell bound M = shellMass n; no global
projector or adjoint identification is added. This file does not transfer
uncapped ideal outputs to capped data, or assert infinite-Fock/domain/Dyson,
sharp 3^R, global physical identification, noise or resource guarantees.
-/

@[expose] public section

noncomputable section
namespace AbPhLean.C143PhysicalTargetData

open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualRootProgram
open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualFiniteFock
open AbPhLean.C143ActualFiniteFockCutoff
open AbPhLean.C143ActualFiniteFockJets
open AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments
open AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualTargetWitness
open AbPhLean.C143ActualTargetCounting

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- An actual finite-matrix mixed right derivative in physical seconds. -/
def physicalJet (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (w : Word) (A : Mat V Q) : ℂ :=
  mixedRight w.length (fun t => signal Q G J U w A (fun i => J * t i))

/-- Both measured quadratures, for precisely the supplied common finite list. -/
def PhysicalWordDataEq (Q B : ℕ) (G G' : SimpleGraph (Option V))
    (J U : ℝ) (L : WordList) : Prop :=
  ∀ t ∈ L,
    physicalJet Q G J U t.2 (qMatrix Q B) =
      physicalJet Q G' J U t.2 (qMatrix Q B) ∧
    physicalJet Q G J U t.2 (pMatrix Q B) =
      physicalJet Q G' J U t.2 (pMatrix Q B)

/-- A recipe selects its finite word data and one sufficient cap/readout cutoff. -/
def PhysicalRecipeDataEq (G G' : SimpleGraph (Option V)) (J U : ℝ)
    (P : Recipe) : Prop :=
  PhysicalWordDataEq (aDegree P + 10) (aDegree P + 10) G G' J U
    (recipeWords (J : ℂ) (U : ℂ) P)

theorem physicalJet_scaling (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 < J) (w : Word) (A : Mat V Q) :
  physicalJet Q G J U w A = (J : ℂ) ^ w.length * jetRight Q G J U w A :=
  physical_derivative_scaling Q G J U hJ w A

/-- Cancel only the common nonzero physical-time factor; no time reversal. -/
theorem normalized_jets_eq_of_physical_data (Q B : ℕ)
    (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J)
    (L : WordList) (hd : PhysicalWordDataEq Q B G G' J U L)
    (t : WordTerm) (ht : t ∈ L) :
  jetRight Q G J U t.2 (qMatrix Q B) = jetRight Q G' J U t.2 (qMatrix Q B) ∧
  jetRight Q G J U t.2 (pMatrix Q B) = jetRight Q G' J U t.2 (pMatrix Q B) := by
  have hz : (J : ℂ) ^ t.2.length ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (ne_of_gt hJ)
  obtain ⟨hq, hp⟩ := hd t ht
  rw [physicalJet_scaling Q G J U hJ, physicalJet_scaling Q G' J U hJ] at hq hp
  exact ⟨mul_left_cancel₀ hz hq, mul_left_cancel₀ hz hp⟩

theorem wordResponse_eq_of_physical_data (Q B : ℕ)
    (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J)
    (L : WordList) (hd : PhysicalWordDataEq Q B G G' J U L)
    (t : WordTerm) (ht : t ∈ L) :
  wordResponse Q B G J U t.2 = wordResponse Q B G' J U t.2 := by
  obtain ⟨hq, hp⟩ := normalized_jets_eq_of_physical_data Q B G G' J U hJ L hd t ht
  simp only [wordResponse, hq, hp]

/-- Termwise equality of measured data gives equality of the literal recipe sum. -/
theorem recipeResponse_eq_of_physical_data (Q B : ℕ)
    (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J)
    (P : Recipe)
    (hd : PhysicalWordDataEq Q B G G' J U (recipeWords (J : ℂ) (U : ℂ) P)) :
  recipeResponse Q B G J U P = recipeResponse Q B G' J U P := by
  unfold recipeResponse
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [wordResponse_eq_of_physical_data Q B G G' J U hJ _ hd t ht]

/-- The accepted minus sign cancels after the sufficient finite cutoff bridge. -/
theorem recipe_vacuum_eq_of_physical_data (Q B : ℕ)
    (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (P : Recipe) (hQ : aDegree P + 10 ≤ Q) (hB : aDegree P + 10 ≤ B)
    (hd : PhysicalWordDataEq Q B G G' J U (recipeWords (J : ℂ) (U : ℂ) P)) :
  vacuum (Recipe.eval G (J : ℂ) (U : ℂ) P) =
    vacuum (Recipe.eval G' (J : ℂ) (U : ℂ) P) := by
  have hr := recipeResponse_eq_of_physical_data Q B G G' J U hJ P hd
  rw [recipeResponse_eq Q B G J U (ne_of_gt hJ) (ne_of_gt hU) P hQ hB,
    recipeResponse_eq Q B G' J U (ne_of_gt hJ) (ne_of_gt hU) P hQ hB] at hr
  exact neg_injective hr

theorem recipe_vacuum_eq_of_recipe_data
    (G G' : SimpleGraph (Option V)) (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (P : Recipe) (hd : PhysicalRecipeDataEq G G' J U P) :
  vacuum (Recipe.eval G (J : ℂ) (U : ℂ) P) =
    vacuum (Recipe.eval G' (J : ℂ) (U : ℂ) P) :=
  recipe_vacuum_eq_of_physical_data _ _ G G' J U hJ hU P le_rfl le_rfl hd

/-- The combinatorial count consequence uses the existing exact factorial formula. -/
theorem rooted_counts_eq_of_targetPhi_eq
    (G G' : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V))))
    (J U : ℝ) (hJ : J ≠ 0)
    (hp : targetPhi G F J U = targetPhi G' F J U) :
  Nat.card (RootedIso F G) = Nat.card (RootedIso F G') := by
  rw [targetPhi_eq_rootedIso G F J U hJ, targetPhi_eq_rootedIso G' F J U hJ] at hp
  have hn : ((Fintype.card V).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card V)
  have hc := congrArg (fun z : ℂ => z * ((Fintype.card V).factorial : ℂ)) hp
  simp only [div_mul_cancel₀ _ hn] at hc
  exact_mod_cast hc

theorem rooted_iso_iff_of_counts_eq
    (G G' : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V))))
    (hc : Nat.card (RootedIso F G) = Nat.card (RootedIso F G')) :
  Nonempty (RootedIso F G) ↔ Nonempty (RootedIso F G') := by
  let : Finite (RootedIso F G) := Finite.of_equiv _ (matchingIsoEquiv G F)
  let : Finite (RootedIso F G') := Finite.of_equiv _ (matchingIsoEquiv G' F)
  constructor
  · intro h
    let : Nonempty (RootedIso F G) := h
    have hpos : 0 < Nat.card (RootedIso F G') := hc ▸ Nat.card_pos
    exact (Nat.card_pos_iff.mp hpos).1
  · intro h
    let : Nonempty (RootedIso F G') := h
    have hpos : 0 < Nat.card (RootedIso F G) := hc.symm ▸ Nat.card_pos
    exact (Nat.card_pos_iff.mp hpos).1

/-- The one common recipe's finite physical data determine its rooted target count.
    Pair/reversal and BOTH Access packages are part of the joined conclusion. -/
theorem physical_target_data_join
    (G G' : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V))))
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U) (S : Recipe)
    (hS : Recipe.eval G (J : ℂ) (U : ℂ) S = bWeight (fun _ : V => 1))
    (hS' : Recipe.eval G' (J : ℂ) (U : ℂ) S = bWeight (fun _ : V => 1))
    (hd : PhysicalRecipeDataEq G G' J U (targetPhiRecipe F J U S)) :
  let P := targetPhiRecipe F J U S
  let N := aDegree P + 10
  TargetRecipeFacts G F J U S ∧ TargetRecipeFacts G' F J U S ∧
    recipeResponse N N G J U P = recipeResponse N N G' J U P ∧
    targetPhi G F J U = targetPhi G' F J U ∧
    Nat.card (RootedIso F G) = Nat.card (RootedIso F G') ∧
    (Nonempty (RootedIso F G) ↔ Nonempty (RootedIso F G')) := by
  dsimp only
  have hf := target_recipe_facts_of_collective G F J U (ne_of_gt hJ) (ne_of_gt hU) S hS
  have hf' := target_recipe_facts_of_collective G' F J U (ne_of_gt hJ) (ne_of_gt hU) S hS'
  have hv := recipe_vacuum_eq_of_recipe_data G G' J U hJ hU _ hd
  rw [hf.2.2.1, hf'.2.2.1] at hv
  change targetPhi G F J U = targetPhi G' F J U at hv
  have hc := rooted_counts_eq_of_targetPhi_eq G G' F J U (ne_of_gt hJ) hv
  exact ⟨hf, hf', recipeResponse_eq_of_physical_data _ _ G G' J U hJ _ hd,
    hv, hc, rooted_iso_iff_of_counts_eq G G' F hc⟩

/-- A finite measured prefix derives the actual rational moment-data equality. -/
theorem moment_data_eq_of_physical_prefix
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hm : ∀ k : Fin (Fintype.card V), PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val)) :
  actualMomentData G = actualMomentData G' := by
  funext k
  have hv := recipe_vacuum_eq_of_recipe_data G G' J U hJ hU _ (hm k)
  have hg := ((actual_first_n_data G hG J U (ne_of_gt hJ) (ne_of_gt hU)).2 k).2.1
  have hg' := ((actual_first_n_data G' hG' J U (ne_of_gt hJ) (ne_of_gt hU)).2 k).2.1
  rw [hg, hg'] at hv
  exact_mod_cast hv

/-- Connected two-stage finite data: the moment prefix derives the SAME S, then
    its target suffix gives the joined physical response and rooted count. -/
theorem connected_physical_data_join
    (G G' : SimpleGraph (Option V)) (hG : G.Connected) (hG' : G'.Connected)
    (F : SimpleGraph (Option (Fin (Fintype.card V))))
    (J U : ℝ) (hJ : 0 < J) (hU : 0 < U)
    (hm : ∀ k : Fin (Fintype.card V), PhysicalRecipeDataEq G G' J U
      (actualMomentRecipe (Fintype.card V) J U k.val))
    (ht : PhysicalRecipeDataEq G G' J U
      (targetPhiRecipe F J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)))) :
  actualMomentData G = actualMomentData G' ∧
    ∃ S : Recipe,
      S = collectiveRecipe (Fintype.card V) J U (actualNormalizer G) ∧
      S = collectiveRecipe (Fintype.card V) J U (actualNormalizer G') ∧
      let P := targetPhiRecipe F J U S
      let N := aDegree P + 10
      TargetRecipeFacts G F J U S ∧ TargetRecipeFacts G' F J U S ∧
        recipeResponse N N G J U P = recipeResponse N N G' J U P ∧
        targetPhi G F J U = targetPhi G' F J U ∧
        Nat.card (RootedIso F G) = Nat.card (RootedIso F G') ∧
        (Nonempty (RootedIso F G) ↔ Nonempty (RootedIso F G')) := by
  have hmom := moment_data_eq_of_physical_prefix G G' hG hG' J U hJ hU hm
  obtain ⟨S, hs, hs', hS, hS'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U
      (ne_of_gt hJ) (ne_of_gt hU) hmom
  refine ⟨hmom, S, hs, hs', ?_⟩
  have hd : PhysicalRecipeDataEq G G' J U (targetPhiRecipe F J U S) := by
    rw [hs]
    exact ht
  exact physical_target_data_join G G' F J U hJ hU S hS.1 hS'.1 hd

end AbPhLean.C143PhysicalTargetData
