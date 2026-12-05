/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalPairPopulationSplit
public import LeanPool.C187.C187CrossPopulationInsertion

/-! # Physical population coordinates -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "P" => (Fin N → KatoPlane) × (Fin M → KatoPlane)

/-- Regroup native trap coordinates into the two ordered populations. -/
def configurationPopulationEquiv (N M : ℕ) :
    Configuration N M ≃ᵐ (Fin N → KatoPlane) × (Fin M → KatoPlane) :=
  ((particleAxisReindex (N + M)).toHomeomorph.toMeasurableEquiv.trans
    (katoEuclideanEquiv (N + M)).symm).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => KatoPlane)
      (finSumFinEquiv : Fin N ⊕ Fin M ≃ Fin (N + M)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => KatoPlane))

theorem configurationPopulationEquiv_apply (x : X) :
    configurationPopulationEquiv N M x =
      ((fun i : Fin N => labeledPositions x (Fin.castAdd M i)),
        (fun j : Fin M => labeledPositions x (Fin.natAdd N j))) := by
  let e : Fin N ⊕ Fin M ≃ Fin (N + M) := finSumFinEquiv
  have h (q : Fin N ⊕ Fin M) :
      MeasurableEquiv.piCongrLeft (fun _ => KatoPlane) e.symm
        (labeledPositions x) q = labeledPositions x (e q) := by
    simpa only [e.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => KatoPlane)
        (labeledPositions x) (e q)
  change MeasurableEquiv.sumPiEquivProdPi (fun _ => KatoPlane)
    (MeasurableEquiv.piCongrLeft (fun _ => KatoPlane) e.symm
      ((katoEuclideanEquiv (N + M)).symm (particleAxisReindex (N + M) x))) = _
  rw [inverseKatoEuclidean_particleAxisReindex]
  apply Prod.ext <;> funext i
  · exact h (.inl i)
  · exact h (.inr i)

theorem measurePreserving_configurationPopulationEquiv :
    MeasurePreserving (configurationPopulationEquiv N M) := by
  have h : (configurationPopulationEquiv N M : X → P) = _ :=
    funext configurationPopulationEquiv_apply
  rw [h]
  exact measurePreserving_configuration_population_split

/-- The literal many-body kernel times the ground state, regrouped by species. -/
theorem heatedSlater_population_product (ωx ωy t : ℝ) (x y : X) :
    configurationHarmonicMehler ωx ωy t x y * zeroCouplingWavefunction ωx ωy y =
      heatedPopulationSlater ωx ωy t (configurationPopulationEquiv N M x).1
        (configurationPopulationEquiv N M y).1 *
      heatedPopulationSlater ωx ωy t (configurationPopulationEquiv N M x).2
        (configurationPopulationEquiv N M y).2 := by
  rw [configurationHarmonicMehler_population_factorization,
    configurationPopulationEquiv_apply, configurationPopulationEquiv_apply]
  unfold heatedPopulationSlater populationSlater zeroCouplingWavefunction
  have hN (i : Fin N) :
      (∏ j : Fin 2, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy j) t
        (x (Fin.castAdd M i, j)) (y (Fin.castAdd M i, j))) =
        planarOscillatorMehler ωx ωy t (labeledPositions x (Fin.castAdd M i))
          (labeledPositions y (Fin.castAdd M i)) := by
    rw [Fin.prod_univ_two]
    rfl
  have hM (i : Fin M) :
      (∏ j : Fin 2, harmonicMehlerAxis (hermiteAxisFrequency ωx ωy j) t
        (x (Fin.natAdd N i, j)) (y (Fin.natAdd N i, j))) =
        planarOscillatorMehler ωx ωy t (labeledPositions x (Fin.natAdd N i))
          (labeledPositions y (Fin.natAdd N i)) := by
    rw [Fin.prod_univ_two]
    rfl
  simp_rw [hN, hM]
  simp only [labeledPositions, trapAxis]
  unfold longitudinalFirst longitudinalSecond trapAxis
  ring

end

end C187.PassB
