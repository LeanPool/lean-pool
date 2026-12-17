/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedDimension
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedTrace
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # Trace of the projection onto the minimum occupancy -/


open Equiv MonoidAlgebra Finset Matrix MeasureTheory
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {N d : ℕ}

/-- The diagonal projector onto assignments with the prescribed multiplicity of the last label. -/
public noncomputable def lastProj (d N t : ℕ) :
    Matrix (Fin N → Fin (d+1)) (Fin N → Fin (d+1)) ℂ :=
  Matrix.diagonal fun f => if fillContent f (Fin.last d) = t then 1 else 0

theorem lastProj_eq {t : ℕ} (ht : t ≤ N) :
    lastProj d N (N-t) = branchLift ht (1 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) := by
  ext f g
  rw [branchLift_one_apply]
  by_cases h : f = g <;> simp [lastProj, h]

public theorem lastProj_mulVec (t : ℕ) (v : (Fin N → Fin (d + 1)) → ℂ)
    (f : Fin N → Fin (d + 1)) :
    (lastProj d N t *ᵥ v) f = if fillContent f (Fin.last d) = t then v f else 0 := by
  simp [lastProj, Matrix.mulVec_diagonal]

theorem trace_schur (ν : Nat.Partition N) :
    Matrix.trace (centralProj (d := d) ν) =
    spechtChar ν 1 * Complex.ofReal (schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin d =>
      (1 : ℝ))) := by
  have h := trace_centralProj_mul_tensorMat_eq ν (1 : Matrix (Fin d) (Fin d) ℂ)
  rwa [tensorMat_one, Matrix.mul_one, Matrix.mul_one, trace_tensorAction_youngIdempotent] at h

theorem trace_lastProj (ν : Nat.Partition N)
    (hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ d + 1) :
    Matrix.trace (centralProj ν * lastProj d N ((YoungDiagram.ofPartition ν).rowLen d)) =
    (minFraction (YoungDiagram.ofPartition ν) d : ℂ) * Matrix.trace (centralProj (d := d+1) ν) := by
  let α := YoungDiagram.ofPartition ν
  let t := (truncateRows α d).card
  have hcard : t + α.rowLen d = N := (truncateRows_card hc).trans (YoungDiagram.card_ofPartition ν)
  have ht : t ≤ N := by omega
  let η : Nat.Partition t := (truncateRows α d).toPartition rfl
  have hη : YoungDiagram.ofPartition η = truncateRows α d :=
    YoungDiagram.ofPartition_toPartition rfl
  change Matrix.trace (centralProj ν * lastProj d N (α.rowLen d)) = _
  rw [show α.rowLen d = N-t by omega, lastProj_eq ht, ← sum_centralProj_eq_one,
    branchLift_sum, Matrix.mul_sum, Matrix.trace_sum, sum_eq_single η _ (by simp)]
  · rw [trace_centralProj_mul_branchLift ht η ν _ (central_perm η) (centralProj_mul_self η),
      ite_eq_left (by rw [hη]; exact truncateRows_hor hc),
      trace_schur, trace_schur, hη, truncateRows_schur (α := α) hc, Complex.ofReal_mul]
    have hf := spechtChar_one_ne_zero' η
    field_simp
    rfl
  · intro μ _ hne
    by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ d
    · rw [trace_centralProj_mul_branchLift ht μ ν _ (central_perm μ) (centralProj_mul_self μ),
        ite_eq_right]
      intro h
      exact hne (ofPartition_injective ((truncateRows_unique h.1 hμ
        (YoungDiagram.card_ofPartition μ)).trans hη.symm))
    · rw [centralProj_eq_zero_of_lt_colLen μ (not_le.mp hμ)]
      simp [branchLift, liftCoh_zero]

public theorem average_lastProj (ν : Nat.Partition N)
    (hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ d + 1)
    (v : (Fin N → Fin (d + 1)) → ℂ) :
    (∫ U, star (tensorOrbit v U) ⬝ᵥ
      ((centralProj ν * lastProj d N ((YoungDiagram.ofPartition ν).rowLen d)) *ᵥ
        tensorOrbit v U) ∂unitaryHaar (d+1)) =
      (minFraction (YoungDiagram.ofPartition ν) d : ℂ) * star v ⬝ᵥ (centralProj ν *ᵥ v) := by
  apply average_test ν hc v _ _ _ (trace_lastProj ν hc)
  have he := (truncateRows_card hc).trans (YoungDiagram.card_ofPartition ν)
  generalize (truncateRows (YoungDiagram.ofPartition ν) d).card = t at he
  have ht : t ≤ N := by omega
  rw [show (YoungDiagram.ofPartition ν).rowLen d = N-t by omega, lastProj_eq ht]
  exact branchLift_comm_permTensorMat ht _

end Lieb.Durfee
