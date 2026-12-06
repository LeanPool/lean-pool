/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenCapLimit
public import LeanPool.BoseHubbardRootIdentification.C143SectorGrowth
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Exact normalized matrix action of the lifted C143 cap

The finite total-number subspace uses the accepted normalized occupation
coordinates. The lifted Hamiltonian agrees with the physical finite matrix
on this subspace. -/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace LinearPMap Matrix
open scoped Matrix.Norms.Operator

namespace AbPhLean.C143DrivenDomain

open C143UncappedLadderCore C143OccupationHilbert C143OccupationSectorSum
  C143OccupationHamiltonian C143FiniteCoreHamiltonianFidelity C143LiteralNumberSectors
  C143ActualRootAlgebra C143ActualGeneratedLie C143ActualFiniteFock C143ActualPermittedAdjointWords

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem capCore_eq_sum (Q : ℕ) (x : CapHilbert V Q) :
    capCore Q x = ∑ n : Occ V Q, Finsupp.single (occ n) (x n) := by
  ext k
  by_cases hk : total k ≤ Q
  · let n := occupationToOcc Q k hk
    have he : occ n = k := occ_occupationToOcc Q k hk
    rw [← he, capCore_same, Finsupp.finsetSum_apply, Finset.sum_eq_single n]
    · simp
    · intro j hj hjn
      have hne : occ j ≠ occ n := fun h => hjn (C143ActualFiniteFock.occ_injective Q h)
      simp [hne]
    · simp
  · rw [capCore_other _ _ hk, Finsupp.finsetSum_apply]
    symm
    exact Finset.sum_eq_zero fun n _ => Finsupp.single_eq_of_ne' fun h => hk (h ▸ total_occ_le n)

/-- The accepted cutoff occupation vectors, included in the full occupation
space by extending their normalized amplitudes by zero. -/
def capEmbed (Q : ℕ) : CapHilbert V Q →ₗᵢ[ℂ] Hilbert V where
  toLinearMap := {
    toFun := fun x => embedCore (capCore Q x)
    map_add' := fun x y => by
      rw [capCore_eq_sum, capCore_eq_sum Q x, capCore_eq_sum Q y]
      simp only [PiLp.add_apply, Finsupp.single_add, Finset.sum_add_distrib, map_add]
    map_smul' := fun c x => by
      rw [capCore_eq_sum, capCore_eq_sum Q x]
      change embedCore (∑ n : Occ V Q, Finsupp.single (occ n) (c • x n)) =
        c • embedCore (∑ n : Occ V Q, Finsupp.single (occ n) (x n))
      rw [← _root_.map_smul, Finset.smul_sum]
      simp only [Finsupp.smul_single] }
  norm_map' x := by
    change ‖embedCore (capCore Q x)‖ = ‖x‖
    rw [norm_embedCore, coreNorm, capCore_sqNorm, Real.sqrt_sq (norm_nonneg x)]

@[simp] theorem capEmbed_same (Q : ℕ) (x : CapHilbert V Q) (n : Occ V Q) :
    capEmbed Q x (occ n) = x n := capCore_same x n

@[simp] theorem capEmbed_other (Q : ℕ) (x : CapHilbert V Q) (n : Occupation V)
    (hn : ¬ total n ≤ Q) : capEmbed Q x n = 0 := capCore_other x n hn

@[simp] theorem totalCap_capEmbed (Q : ℕ) (x : CapHilbert V Q) :
    totalCap Q (capEmbed Q x) = capEmbed Q x := by
  ext n
  by_cases hn : total n ≤ Q
  · rw [totalCap_apply, ite_eq_left hn]
  · rw [totalCap_apply, ite_eq_right hn, capEmbed_other _ _ _ hn]

/-- The subspace given by the normalized finite coordinates is exactly the
range of the manuscript's total-number projection. -/
theorem range_capEmbed (Q : ℕ) :
    Set.range (capEmbed (V := V) Q) = Set.range (totalCap (V := V) Q) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨capEmbed Q x, totalCap_capEmbed Q x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 (fun n : Occ V Q => x (occ n)), ?_⟩
    ext n
    by_cases hn : total n ≤ Q
    · rw [totalCap_apply, ite_eq_left hn]
      let k := occupationToOcc Q n hn
      have hk : occ k = n := occ_occupationToOcc Q n hn
      rw [← hk, capEmbed_same]
    · rw [totalCap_apply, ite_eq_right hn, capEmbed_other _ _ _ hn]

/-- The physical finite matrix before rescaling the time convention. -/
def physicalCapMatrix (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ) :
    Mat V Q :=
  hMatrix Q G J U + β • creMatrix Q none + (star β) • annMatrix Q none

private theorem matrixQ_mulVec_capCore (Q : ℕ) (A : Op V) (x : CapHilbert V Q) (n : Occ V Q) :
    (encodePolynomial (A (decodePolynomial (capCore Q x)))) (occ n) =
      (matrixQ Q A *ᵥ x.ofLp) n := by
  rw [capCore_eq_sum, map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  rw [show decodePolynomial (Finsupp.single (occ k) (x k)) = x k • ket (occ k) by
      simp [decodePolynomial, Finsupp.linearCombination_single]]
  simp only [map_smul, Finsupp.smul_apply, encodePolynomial_apply, matrixQ, encodeQ,
    smul_eq_mul, mul_comm]

private theorem capCreation_coeff (Q : ℕ) (i : Option V) (x : CapHilbert V Q) (n : Occ V Q) :
    creation i (capCore Q x) (occ n) = (creMatrix Q i *ᵥ x.ofLp) n := by
  rw [Matrix.mulVec, dotProduct]
  classical
  by_cases h : ∃ k : Occ V Q, occ n = occ k + Finsupp.single i 1
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · rw [creMatrix, Matrix.conjTranspose_apply, annMatrix, ite_eq_left hk]
      rw [show star ((Real.sqrt ((occ n i : ℕ) : ℝ) : ℝ) : ℂ) =
          (Real.sqrt ((occ n i : ℕ) : ℝ) : ℂ) by
            simp]
      conv_lhs => rw [hk, creation_raise, capCore_same]
      rw [hk]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    · intro j hj hjk
      have hne : occ n ≠ occ j + Finsupp.single i 1 := fun he =>
        hjk (C143ActualFiniteFock.occ_injective Q (add_right_cancel (he.symm.trans hk)))
      simp [creMatrix, annMatrix, hne]
    · simp
  · have hnot : occ n ∉ Set.range (raiseEmb i : Occupation V → Occupation V) := by
      rintro ⟨m, hm⟩
      have hle : total m ≤ Q := by
        have hq := total_occ_le n
        rw [← hm, raiseEmb_apply, total_raise] at hq
        omega
      let k := occupationToOcc Q m hle
      exact h ⟨k, by rw [occ_occupationToOcc, ← hm, raiseEmb_apply]⟩
    rw [creation, Finsupp.embDomain_of_notMem_range _ _ _ hnot]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : occ n ≠ occ k + Finsupp.single i 1 := fun he => h ⟨k, he⟩
    simp [creMatrix, annMatrix, hne]

private theorem capAnnihilation_coeff (Q : ℕ) (i : Option V) (x : CapHilbert V Q)
    (n : Occ V Q) :
    annihilation i (capCore Q x) (occ n) = (annMatrix Q i *ᵥ x.ofLp) n := by
  have h := congrArg (fun ψ : Core V => ψ (occ n)) (capCore_ann i x)
  simpa only [capCore_same, capAnn_apply, Matrix.mulVec, dotProduct] using h.symm

theorem cappedHamiltonian_capEmbed_domain (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (β : ℂ) (x : CapHilbert V Q) :
    capEmbed Q x ∈ (cappedHamiltonian G J U Q β).domain :=
  (cappedHamiltonian_domain G J U Q β).symm ▸
    embedCore_mem_occupationHamiltonian G J U (capCore Q x)

private theorem occupationHamiltonian_capEmbed_other (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (x : CapHilbert V Q) (n : Occupation V) (hn : ¬ total n ≤ Q) :
    occupationHamiltonian G J U (coreDomainMap G J U (capCore Q x)) n = 0 := by
  let ns : Sector V (total n) := ⟨n, rfl⟩
  have hz : sectorRepr (capEmbed Q x) (total n) = 0 := by
    apply WithLp.ofLp_injective
    funext k
    rw [show (sectorRepr (capEmbed Q x) (total n)).ofLp k =
        sectorRepr (capEmbed Q x) (total n) k from rfl, sectorRepr_apply]
    exact capEmbed_other Q x k.val (by rw [k.property]; exact hn)
  rw [← show sectorRepr (occupationHamiltonian G J U
      (coreDomainMap G J U (capCore Q x))) (total n) ns = _ from sectorRepr_apply _ _ ns,
    occupationHamiltonian_sector_action]
  change blockOperator (total n) G J U (sectorRepr (capEmbed Q x) (total n)) ns = 0
  rw [hz, map_zero]; rfl

private theorem cappedDrive_capEmbed (Q : ℕ) (β : ℂ) (x : CapHilbert V Q) :
    cappedDrive Q β (capEmbed Q x) =
      totalCap Q (embedCore (β • creation none (capCore Q x) +
        (star β) • annihilation none (capCore Q x))) := by
  have hd (y : Hilbert V) (hy : HalfNumberDomain y) (he : y = capEmbed Q x) :
      driveOnHalf β y hy = embedCore (β • creation none (capCore Q x) +
        (star β) • annihilation none (capCore Q x)) := by
    subst y
    change driveOnHalf β (embedCore (capCore Q x)) (halfNumberDomain_embedCore _) = _
    simp only [driveOnHalf, creationOnHalf_embedCore, annihilationOnHalf_embedCore,
      map_add, map_smul]
  rw [cappedDrive_apply, hd _ _ (totalCap_capEmbed Q x)]

/-- The actual lifted Hamiltonian maps the finite subspace to itself with
exactly the manuscript's physical matrix action. -/
theorem cappedHamiltonian_capEmbed (Q : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (β : ℂ) (x : CapHilbert V Q) :
    cappedHamiltonian G J U Q β ⟨capEmbed Q x, cappedHamiltonian_capEmbed_domain Q G J U β x⟩ =
      capEmbed Q
        (Matrix.toEuclideanCLM (n := Occ V Q) (𝕜 := ℂ) (physicalCapMatrix Q G J U β) x) := by
  change occupationHamiltonian G J U (coreDomainMap G J U (capCore Q x)) +
    cappedDrive Q β (capEmbed Q x) = _
  ext n
  change occupationHamiltonian G J U (coreDomainMap G J U (capCore Q x)) n +
    cappedDrive Q β (capEmbed Q x) n = _
  by_cases hn : total n ≤ Q
  · let k := occupationToOcc Q n hn
    have hk : occ k = n := occ_occupationToOcc Q n hn
    rw [← hk, capEmbed_same, cappedDrive_capEmbed, totalCap_apply, ite_eq_left (total_occ_le k)]
    rw [show occupationHamiltonian G J U (coreDomainMap G J U (capCore Q x)) =
      occupationCoreAction G J U (capCore Q x) from rfl, occupationCoreAction_eq]
    change (encodePolynomial (hamiltonian G (J : ℂ) (U : ℂ)
      (decodePolynomial (capCore Q x)))) (occ k) +
      (β * creation none (capCore Q x) (occ k) +
      (star β) * annihilation none (capCore Q x) (occ k)) =
      (physicalCapMatrix Q G J U β *ᵥ x.ofLp) k
    rw [matrixQ_mulVec_capCore, matrix_hamiltonian, capCreation_coeff,
      capAnnihilation_coeff, physicalCapMatrix]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    abel
  · rw [capEmbed_other _ _ _ hn, occupationHamiltonian_capEmbed_other _ _ _ _ _ _ hn,
      cappedDrive_capEmbed, totalCap_apply, ite_eq_right hn, add_zero]


end AbPhLean.C143DrivenDomain
