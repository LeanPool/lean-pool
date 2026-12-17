/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedOrbit
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedOccupancy
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # The projected quadratic form averaged over unitary rotations -/

public section

open Equiv MonoidAlgebra Finset Matrix MeasureTheory
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {N d q n s : ℕ}

/-- The quadratic form of the isotypic projection. -/
@[expose] noncomputable def centralQuad (ν : Nat.Partition N)
    (v : (Fin N → Fin d) → ℂ) := star v ⬝ᵥ (centralProj ν *ᵥ v)

private theorem quad_prod (x : (Fin N → Fin d) → ℂ) (w : (Fin q → Fin d) → ℂ)
    (ν : Nat.Partition (N + q)) :
    centralQuad ν (prodT x w) = ∑ μ, eigenW x w μ ν := by
  simp only [centralQuad, eigenW, ← dotProduct_sum, ← Matrix.sum_mulVec, ← map_sum,
    ← sum_mul, sum_centralIdempotent, map_one, one_mul, centralProj]

private theorem last_comm (ν : Nat.Partition N) {t : ℕ} (ht : t ≤ N) :
    centralProj ν * lastProj d N t = lastProj d N t * centralProj ν := by
  rw [← Nat.sub_sub_self ht, lastProj_eq (Nat.sub_le _ _)]
  exact branchLift_comm_tensorAction _ _ _

private theorem quad_proj (ν : Nat.Partition N) {t : ℕ} (ht : t ≤ N)
    (v : (Fin N → Fin (d + 1)) → ℂ) :
    centralQuad ν (lastProj d N t *ᵥ v) =
      star v ⬝ᵥ ((centralProj ν * lastProj d N t) *ᵥ v) := by
  let P := lastProj d N t
  have hP : Pᴴ = P := by
    ext i j
    simp only [P,lastProj,Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hi : P * P = P := by
    ext i j
    simp only [P,lastProj,Matrix.diagonal_mul, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  unfold centralQuad
  rw [star_mulVec, ← dotProduct_mulVec, hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← last_comm ν ht, Matrix.mul_assoc, hi]

/-- The trace of the slot projection restricted to one isotypic component, divided by its rank. -/
@[expose] noncomputable def projectedScalar (ν : Nat.Partition N) (d t : ℕ) :=
  Matrix.trace (centralProj ν * lastProj d N t) / Matrix.trace (centralProj (d := d + 1) ν)

private theorem projected_scalar_min (ν : Nat.Partition N)
    (hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ d + 1) :
    projectedScalar ν d ((YoungDiagram.ofPartition ν).rowLen d) =
      (minFraction (YoungDiagram.ofPartition ν) d : ℂ) := by
  rw [projectedScalar, trace_lastProj ν hc, mul_div_cancel_right₀ _
    (trace_centralProj_ne_zero ν hc)]

private theorem average_projected_quad (ν : Nat.Partition N) {t : ℕ} (ht : t ≤ N)
    (v : (Fin N → Fin (d + 1)) → ℂ) :
    (∫ U, centralQuad ν (lastProj d N t *ᵥ tensorOrbit v U) ∂unitaryHaar (d + 1)) =
       projectedScalar ν d t * centralQuad ν v := by
  simp_rw [quad_proj ν ht]
  by_cases hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ d + 1
  · apply average_test ν hc v _ _ _ _
    · rw [← Nat.sub_sub_self ht, lastProj_eq (Nat.sub_le _ _)]
      exact branchLift_comm_permTensorMat _ _
    · rw [projectedScalar, div_mul_cancel₀ _ (trace_centralProj_ne_zero ν hc)]
  simp [centralQuad, centralProj_eq_zero_of_lt_colLen ν (not_le.mp hc)]

private theorem quad_continuous (ν : Nat.Partition N) (t : ℕ)
    (v : (Fin N → Fin (d + 1)) → ℂ) :
    Continuous fun U => centralQuad ν (lastProj d N t *ᵥ tensorOrbit v U) := by
  simp only [centralQuad, Matrix.mulVec, dotProduct, Pi.star_apply]
  have h := continuous_tensorOrbit_apply v
  fun_prop

theorem sum_quad_pos {t : ℕ} (ht : t ≤ N) (v : (Fin N → Fin (d + 1)) → ℂ)
    (f : Nat.Partition N → ℂ)
    (h : ∀ U, 0 ≤ ∑ ν, centralQuad ν (lastProj d N t *ᵥ tensorOrbit v U) * f ν) :
    0 ≤ (∑ ν, projectedScalar ν d t * centralQuad ν v * f ν).re := by
  have hi : ∀ ν ∈ (univ : Finset (Nat.Partition N)),
      Integrable (fun U => centralQuad ν (lastProj d N t *ᵥ tensorOrbit v U) * f ν)
        (unitaryHaar (d + 1)) := fun ν _ => integrable_of_continuous_unitary
            ((quad_continuous ν t v).mul continuous_const)
  have he : 0 ≤ ∫ U, RCLike.re (∑ ν, centralQuad ν (lastProj d N t *ᵥ tensorOrbit v U) * f ν)
      ∂unitaryHaar (d + 1) := integral_nonneg
    (fun U => (Complex.nonneg_iff.mp (h U)).1)
  rw [integral_re (integrable_finsetSum _ hi), integral_finsetSum _ hi] at he
  simp_rw [integral_mul_const, average_projected_quad _ ht] at he
  exact he

theorem sector_quad (γ : Nat.Partition s) (a : (Fin s → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (f : Finset (ℕ × ℕ) → ℚ) :
    (sectorMass γ a w f : ℂ) =
      ∑ ν, centralQuad ν (prodT (dualTN a) w) *
        (f (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
          2) (YoungDiagram.ofPartition ν)) : ℂ) := by
  rw [mass_cast, sum_comm]
  exact sum_congr rfl fun ν _ => by rw [quad_prod, sum_mul]

end Lieb.Durfee
