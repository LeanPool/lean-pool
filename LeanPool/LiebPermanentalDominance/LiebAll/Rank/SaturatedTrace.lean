/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # The average of a permutation-invariant test on one Schur summand -/
open Equiv MonoidAlgebra Finset Matrix MeasureTheory
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {N d : ℕ}

private noncomputable def orbitSum (v : (Fin N → Fin d) → ℂ) :=
  ∑ σ : Perm (Fin N), permTensorMat σ * haarGram v * permTensorMat σ⁻¹

private theorem orbitSum_comm (v : (Fin N → Fin d) → ℂ) (π : Perm (Fin N)) :
    permTensorMat π * orbitSum v = orbitSum v * permTensorMat π := by
  unfold orbitSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, ← Matrix.mul_assoc, ← permTensorMat_mul]
  rw [Matrix.mul_assoc _ (permTensorMat _) (permTensorMat _), ← permTensorMat_mul,
    _root_.mul_inv_rev, _root_.mul_assoc σ⁻¹ π⁻¹, inv_mul_cancel, _root_.mul_one]

private theorem orbitSum_unitary (v : (Fin N → Fin d) → ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * orbitSum v =
      orbitSum v * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) := by
  unfold orbitSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permTensorMat_mul_tensorMat,
    Matrix.mul_assoc _ _ (haarGram v), tensorMat_mul_haarGram_comm,
    Matrix.mul_assoc (permTensorMat σ * _) _ _, permTensorMat_mul_tensorMat,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]

private theorem trace_orbitSum (v : (Fin N → Fin d) → ℂ)
    (P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hP : ∀ σ : Perm (Fin N), permTensorMat σ * P = P * permTensorMat σ) :
    Matrix.trace (P * orbitSum v) = (N.factorial : ℂ) * Matrix.trace (P * haarGram v) := by
  unfold orbitSum
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have he : ∀ σ : Perm (Fin N), Matrix.trace (P * (permTensorMat σ * haarGram v *
    permTensorMat σ⁻¹)) =
      Matrix.trace (P * haarGram v) := by
    intro σ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← permTensorMat_mul, inv_mul_cancel, permTensorMat_one, Matrix.one_mul]
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

public theorem central_perm (ν : Nat.Partition N) (σ : Perm (Fin N)) :
    permTensorMat (d := d) σ * centralProj ν = centralProj ν * permTensorMat (d := d) σ := by
  have := centralIdempotent_mul_comm ν (MonoidAlgebra.single σ (1 : ℂ))
  simpa [centralProj, map_mul, tensorAction_single] using congrArg (tensorAction (d := d)) this

public theorem average_test (ν : Nat.Partition N)
    (hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ d)
    (v : (Fin N → Fin d) → ℂ)
    (P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hP : ∀ σ : Perm (Fin N), permTensorMat σ * P = P * permTensorMat σ)
    (r : ℂ) (hr : Matrix.trace (centralProj ν * P) = r * Matrix.trace (centralProj (d := d) ν)) :
    (∫ U, star (tensorOrbit v U) ⬝ᵥ ((centralProj ν * P) *ᵥ tensorOrbit v U) ∂unitaryHaar d) =
      r * star v ⬝ᵥ (centralProj ν *ᵥ v) := by
  have hcomm : ∀ σ : Perm (Fin N), permTensorMat σ * (centralProj ν * P) =
      centralProj ν * P * permTensorMat σ := by
    intro σ
    rw [← Matrix.mul_assoc, central_perm, Matrix.mul_assoc, hP, Matrix.mul_assoc]
  have hbase : Matrix.trace (centralProj ν * haarGram v) = star v ⬝ᵥ (centralProj ν *ᵥ v) := by
    rw [← integral_star_dotProduct_mulVec]
    have he : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, star (tensorOrbit v U) ⬝ᵥ
        (centralProj ν *ᵥ tensorOrbit v U) = star v ⬝ᵥ (centralProj ν *ᵥ v) := by
      intro U
      let T := tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))
      have hU : Tᴴ * T = 1 := by
        unfold T
        rw [← tensorMat_conjTranspose, tensorMat_mul, ← tensorMat_one]
        congr 1
        funext _
        exact Matrix.UnitaryGroup.star_mul_self U
      change star (T *ᵥ v) ⬝ᵥ (tensorAction _ *ᵥ (T *ᵥ v)) = _
      have hT : tensorAction (centralIdempotent ν) * T = T * tensorAction (centralIdempotent ν) :=
        tensorAction_mul_tensorMat _ _
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hT,
        ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rfl
    simp_rw [he]
    simp
  rw [integral_star_dotProduct_mulVec, ← hbase]
  obtain ⟨c,hc'⟩ := comm_perm_unitary_mul_centralProj (orbitSum v) (orbitSum_comm v)
    (orbitSum_unitary v) ν hc
  apply mul_left_cancel₀ (show (N.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero N)
  rw [← trace_orbitSum v _ hcomm, mul_left_comm, ← trace_orbitSum v _ (central_perm ν),
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hc', Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_mul_comm (centralProj _) (orbitSum v), hc', Matrix.trace_smul, hr, smul_eq_mul,
      smul_eq_mul,
    mul_left_comm]

end Lieb.Durfee
