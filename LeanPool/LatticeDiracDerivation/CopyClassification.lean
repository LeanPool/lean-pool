/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.SpectralProjectors
public import LeanPool.LatticeDiracDerivation.BrillouinZoneAudit
public import LeanPool.LatticeDiracDerivation.FlavorClassification

/-!
# internal-copy classification

This stage keeps the two exhaustive cubical four-component sectors distinct
from momentum-space doubling.  Both sectors intertwine the same derived free
Hamiltonian, their intersection is zero, and every eight-corner amplitude has
their canonical flavor decomposition.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- A pair of four-component amplitudes representing the two exhaustive cubical internal sectors. -/
abbrev FreeFermionCopyPair := CubicalCell4 × CubicalCell4

/-- Applies the same free Dirac Hamiltonian independently to both cubical internal sectors. -/
def freeFermionCopyPairHamiltonian
    (mass px py pz : ℂ) (pair : FreeFermionCopyPair) : FreeFermionCopyPair :=
  (cubicalStandardHamiltonian mass px py pz pair.1,
    cubicalStandardHamiltonian mass px py pz pair.2)

/-- Exchanges the two cubical internal sectors. -/
def freeFermionCopyExchange (pair : FreeFermionCopyPair) : FreeFermionCopyPair :=
  (pair.2, pair.1)

theorem free_fermion_copy_exchange_involution (pair : FreeFermionCopyPair) :
    freeFermionCopyExchange (freeFermionCopyExchange pair) = pair := by
  rfl

theorem free_fermion_copy_exchange_commutes_hamiltonian
    (mass px py pz : ℂ) (pair : FreeFermionCopyPair) :
    freeFermionCopyExchange (freeFermionCopyPairHamiltonian mass px py pz pair) =
      freeFermionCopyPairHamiltonian mass px py pz (freeFermionCopyExchange pair) := by
  rfl

/-- Applies an arbitrary two-by-two complex mixing matrix to the internal-sector pair. -/
def freeFermionCopyMatrixAction
    (a b c d : ℂ) (pair : FreeFermionCopyPair) : FreeFermionCopyPair :=
  (fun component => a * pair.1 component + b * pair.2 component,
    fun component => c * pair.1 component + d * pair.2 component)

theorem free_fermion_standard_hamiltonian_linear_combination
    (mass px py pz a b : ℂ) (z w : CubicalCell4) :
    cubicalStandardHamiltonian mass px py pz
        (fun component => a * z component + b * w component) =
      fun component =>
        a * cubicalStandardHamiltonian mass px py pz z component +
          b * cubicalStandardHamiltonian mass px py pz w component := by
  funext component
  fin_cases component <;>
    simp [cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem free_fermion_every_copy_matrix_commutes_hamiltonian
    (mass px py pz a b c d : ℂ) (pair : FreeFermionCopyPair) :
    freeFermionCopyMatrixAction a b c d
        (freeFermionCopyPairHamiltonian mass px py pz pair) =
      freeFermionCopyPairHamiltonian mass px py pz
        (freeFermionCopyMatrixAction a b c d pair) := by
  apply Prod.ext
  · exact (free_fermion_standard_hamiltonian_linear_combination
      mass px py pz a b pair.1 pair.2).symm
  · exact (free_fermion_standard_hamiltonian_linear_combination
      mass px py pz c d pair.1 pair.2).symm

theorem free_fermion_copy_exchange_is_off_diagonal_matrix (pair : FreeFermionCopyPair) :
    freeFermionCopyMatrixAction 0 1 1 0 pair = freeFermionCopyExchange pair := by
  apply Prod.ext <;> funext component <;>
    simp [freeFermionCopyMatrixAction, freeFermionCopyExchange]

/-- Embeds a pair of four-component sectors into the complete eight-corner cubical amplitude. -/
def freeFermionCopyPairEmbed (pair : FreeFermionCopyPair) : CubicalCell8 :=
  fun corner =>
    cubicalDiracEmbedMinus pair.1 corner +
      cubicalDiracEmbedPlus pair.2 corner

theorem free_fermion_copy_pair_embed_intertwines
    (mass px py pz : ℂ) (pair : FreeFermionCopyPair) :
    cubicalNativeHamiltonian mass px py pz (freeFermionCopyPairEmbed pair) =
      freeFermionCopyPairEmbed (freeFermionCopyPairHamiltonian mass px py pz pair) := by
  funext corner
  have hminus := congrFun
    (cubical_hamiltonian_intertwines_minus mass px py pz pair.1) corner
  have hplus := congrFun
    (cubical_hamiltonian_intertwines_plus mass px py pz pair.2) corner
  fin_cases corner <;>
    simp [freeFermionCopyPairEmbed, freeFermionCopyPairHamiltonian,
      cubicalNativeHamiltonian, cubicalNativeSpatial,
      cubicalBeta, cubicalIncidenceLinear, cubicalGamma,
      cubicalIncidenceSign, cubicalFlip, cubicalFlip0,
      cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1,
      cubicalBit2] at hminus hplus ⊢ <;> linear_combination hminus + hplus

/-- Certificate separating the two internal cubical sectors from momentum-space doubling. -/
structure CopyClassificationCertificate : Prop where
  noMomentumDoublers : FreeFermionBrillouinZoneCertificate
  exhaustiveInternalCopies : CubicalFlavorClassificationCertificate
  minusCopyIntertwines : ∀ mass px py pz z,
    cubicalNativeHamiltonian mass px py pz (cubicalDiracEmbedMinus z) =
      cubicalDiracEmbedMinus (cubicalStandardHamiltonian mass px py pz z)
  plusCopyIntertwines : ∀ mass px py pz z,
    cubicalNativeHamiltonian mass px py pz (cubicalDiracEmbedPlus z) =
      cubicalDiracEmbedPlus (cubicalStandardHamiltonian mass px py pz z)
  exchangeInvolution : ∀ pair,
    freeFermionCopyExchange (freeFermionCopyExchange pair) = pair
  exchangeCommutes : ∀ mass px py pz pair,
    freeFermionCopyExchange (freeFermionCopyPairHamiltonian mass px py pz pair) =
      freeFermionCopyPairHamiltonian mass px py pz (freeFermionCopyExchange pair)
  copyCommutant : ∀ mass px py pz a b c d pair,
    freeFermionCopyMatrixAction a b c d
        (freeFermionCopyPairHamiltonian mass px py pz pair) =
      freeFermionCopyPairHamiltonian mass px py pz
        (freeFermionCopyMatrixAction a b c d pair)
  embeddedPairIntertwines : ∀ mass px py pz pair,
    cubicalNativeHamiltonian mass px py pz (freeFermionCopyPairEmbed pair) =
      freeFermionCopyPairEmbed (freeFermionCopyPairHamiltonian mass px py pz pair)

theorem free_fermion_copy_classification : CopyClassificationCertificate where
  noMomentumDoublers := free_fermion_brillouin_zone_audit
  exhaustiveInternalCopies := cubical_flavor_classification
  minusCopyIntertwines := cubical_hamiltonian_intertwines_minus
  plusCopyIntertwines := cubical_hamiltonian_intertwines_plus
  exchangeInvolution := free_fermion_copy_exchange_involution
  exchangeCommutes := free_fermion_copy_exchange_commutes_hamiltonian
  copyCommutant := free_fermion_every_copy_matrix_commutes_hamiltonian
  embeddedPairIntertwines := free_fermion_copy_pair_embed_intertwines

end
end LeanDirac
