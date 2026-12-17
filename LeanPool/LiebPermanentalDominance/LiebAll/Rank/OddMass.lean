/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

/-! # Linear functionals on the mixed sectors of a product state -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder

namespace Lieb.Durfee

variable {n s : ℕ}

/-- The weighted mass obtained by summing legal removal contributions in the specified sector. -/
@[expose] public noncomputable def sectorMass (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (f : Finset (ℕ × ℕ) → ℚ) : ℝ :=
  ∑ μ : Nat.Partition (s * (n+1)), ∑ ν : Nat.Partition (s * (n+1) + (n+2)),
    (eigenW (dualTN a) w μ ν).re *
      (f (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n+2) (YoungDiagram.ofPartition ν)) : ℝ)

theorem mass_cast (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (f : Finset (ℕ × ℕ) → ℚ) :
    (sectorMass γ a w f : ℂ) =
    ∑ μ : Nat.Partition (s * (n+1)), ∑ ν : Nat.Partition (s * (n+1) + (n+2)),
      eigenW (dualTN a) w μ ν *
      (f (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n+2)
        (YoungDiagram.ofPartition ν)) : ℂ) := by
  simp only [sectorMass, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  congr 1
  exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (eigenW_nonneg (dualTN a) w μ ν)).2])

theorem mass_projected (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (f : Finset (ℕ × ℕ) → ℚ) :
    (sectorMass γ a w f : ℂ) =
    ∑ ν : Nat.Partition (s * (n+1) + (n+2)),
      eigenW (dualTN a) w μc ν *
      (f (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n+2)
        (YoungDiagram.ofPartition ν)) : ℂ) := by
  rw [mass_cast, sum_eq_single μc _ (by simp)]
  intro μ _ hne
  refine sum_eq_zero fun ν _ => ?_
  have hz : centralProj (d := n+2) μ *ᵥ dualTN a = 0 := by
    rw [← ha]
    exact centralProj_mulVec_dualTN γ μ (fun h => hne (ofPartition_injective (h.trans hμc.symm))) a
  rw [eigenW_eq_zero_of_proj _ w ν hz, zero_mul]

theorem mass_one_le (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw' : IsSymT w)
    (h1 : 1 ≤ s) (μ : Nat.Partition (s - 1)) :
    (s.descFactorial 1 : ℂ) * ((n+2 : ℕ) : ℂ) * markedNormSq 1 h1 (by omega) μ a w ≤
      (((n+1).factorial : ℂ)^s)⁻¹ * (sectorMass γ a w (newtonCoeff (n+2) 1) : ℂ) := by
  rw [mass_cast, ← mSumK_eq_sum_eigenW_newtonCoeff γ hc hw a ha w hw' 1 (by omega),
    mSumK_eq_mul_sum_markedNormSq h1 (by omega) a w hw', Nat.choose_one_right, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (fun i _ => markedNormSq_nonneg _ _ _ i a w) (mem_univ μ))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem mass_marked (γ : Nat.Partition s)
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw' : IsSymT w)
    {J : Finset (ℕ × ℕ)} (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J)
    (hjs : J.card ≤ s) (hjq : J.card ≤ n + 2) (μ : Nat.Partition (s - J.card))
    (hμ : YoungDiagram.ofPartition μ = removeDiag (YoungDiagram.ofPartition γ) J) :
    (s.descFactorial J.card : ℂ) * ((n+2).choose J.card : ℂ) *
        markedNormSq J.card hjs hjq μ a w =
      (((n+1).factorial : ℂ)^s)⁻¹ * (∏ x ∈ J, ((((n+2 : ℕ) : ℤ) + boxContent x : ℤ) : ℂ)) *
        (sectorMass γ a w (markedContractionFactor (n+2) J) : ℂ) := by
  have hγcard := YoungDiagram.card_ofPartition γ
  have hμc_card : (compDiag (YoungDiagram.ofPartition γ) s (n+2)).card = s * (n+1) := by
    rw [compDiag_card_eq _ hc.le hγcard.le, hγcard,
      show s * (n+2) = s * (n+1) + s by ring, Nat.add_sub_cancel]
  let μc := (compDiag (YoungDiagram.ofPartition γ) s (n+2)).toPartition hμc_card
  have hμc : YoungDiagram.ofPartition μc = _ := YoungDiagram.ofPartition_toPartition hμc_card
  rw [mass_projected γ a ha w μc hμc]
  exact markedNormSq_eq_sum_eigenW hjs hjq γ hc hw μc hμc J hJ rfl μ hμ a ha w hw'

end Lieb.Durfee
