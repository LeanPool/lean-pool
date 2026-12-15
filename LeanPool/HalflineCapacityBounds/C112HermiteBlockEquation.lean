/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteEntryComparison
public import LeanPool.HalflineCapacityBounds.C112HermiteWeightedTrace
public import LeanPool.HalflineCapacityBounds.C112AppendixABlockLift

/-! The complete matrix determines the weighted bounded operator in Appendix A.5. -/

@[expose] public section


noncomputable section

namespace C112

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The residue block of a physical even index 2j. -/
def evenHermiteBlock (j : ℕ) : Fin 3 :=
  ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- The residue block of a physical odd index 2t+1. -/
def oddHermiteBlock (t : ℕ) : Fin 3 :=
  ⟨t % 3, Nat.mod_lt _ (by decide)⟩

theorem hermiteSamePhysicalBlock (j t : ℕ) :
    evenHermiteBlock j = oddHermiteBlock t ↔ (2 * j) % 3 = (2 * t + 1) % 3 := by
  rw [Fin.ext_iff]
  change (j + 1) % 3 = t % 3 ↔ _
  omega

private theorem inner_blockOffDiagonal (e o : HermiteL2 →L[ℂ] H)
    (M : HermiteL2 →L[ℂ] HermiteL2) (x y : H) :
    ⟪x, blockOffDiagonal e o M y⟫_ℂ =
      ⟪e.adjoint x, M (o.adjoint y)⟫_ℂ + ⟪o.adjoint x, M.adjoint (e.adjoint y)⟫_ℂ := by
  unfold blockOffDiagonal
  simp only [add_apply, inner_add_right, adjoint_comp, adjoint_adjoint, comp_apply]
  rw [adjoint_inner_left, adjoint_inner_left]

private theorem sum_blockOffDiagonal_selfAdjoint (e o : Fin 3 → HermiteL2 →L[ℂ] H)
    (M : Fin 3 → HermiteL2 →L[ℂ] HermiteL2) :
    IsSelfAdjoint (-(1 / 2 : ℂ) • (1 + ∑ s, blockOffDiagonal (e s) (o s) (M s))) := by
  apply isSelfAdjoint_iff'.mpr
  have hcoeff : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp [map_ofNat]
  simp only [map_smulₛₗ, hcoeff, map_add, adjoint_one, map_sum, blockOffDiagonal]
  simp only [adjoint_adjoint]
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  exact add_comm _ _

/-- The physical even/odd matrix entries give the weighted direct-block model.
The even adjoint coordinate formula retains just the physical row; the odd
formula retains the original zero index. -/
theorem eq_weightedHermiteBlocks_of_entries
    (b : HilbertBasis ℕ ℂ H) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
    (e o : Fin 3 → HermiteL2 →L[ℂ] H) (U : HermiteL2 →L[ℂ] HermiteL2)
    (hU : ∀ j t, ⟪hermiteBasis j, U (hermiteBasis t)⟫_ℂ = (hermiteKernel j t : ℂ))
    (hee : ∀ s j, (e s).adjoint (b (2 * j)) =
      if s = evenHermiteBlock j then hermiteBasis ((j + 1) / 3) else 0)
    (heo : ∀ s t, (e s).adjoint (b (2 * t + 1)) = 0)
    (hoe : ∀ s j, (o s).adjoint (b (2 * j)) = 0)
    (hoo : ∀ s t, (o s).adjoint (b (2 * t + 1)) =
      if s = oddHermiteBlock t then hermiteBasis (t / 3) else 0)
    (hEven : ∀ j k, ⟪b (2 * j), D (b (2 * k))⟫_ℂ =
      -(1 / 2 : ℂ) * ⟪b (2 * j), b (2 * k)⟫_ℂ)
    (hOdd : ∀ j k, ⟪b (2 * j + 1), D (b (2 * k + 1))⟫_ℂ =
      -(1 / 2 : ℂ) * ⟪b (2 * j + 1), b (2 * k + 1)⟫_ℂ)
    (hCross : ∀ j t, ⟪b (2 * j), D (b (2 * t + 1))⟫_ℂ = hermiteThreeAngleEntry j t) :
    D = (-(1 / 2 : ℂ)) • (1 + ∑ s, blockOffDiagonal (e s) (o s) (weightedHermiteCross s U)) := by
  let M : Fin 3 → HermiteL2 →L[ℂ] HermiteL2 := fun s => weightedHermiteCross s U
  let Q : H →L[ℂ] H := (-(1 / 2 : ℂ)) • (1 + ∑ s, blockOffDiagonal (e s) (o s) (M s))
  have hinner (x y : H) : ⟪x, Q y⟫_ℂ = -(1 / 2 : ℂ) *
      (⟪x, y⟫_ℂ + ∑ s, (⟪(e s).adjoint x, M s ((o s).adjoint y)⟫_ℂ +
        ⟪(o s).adjoint x, (M s).adjoint ((e s).adjoint y)⟫_ℂ)) := by
    simp only [Q, smul_apply, add_apply, one_apply_eq_self, inner_smul_right, inner_add_right,
      sum_apply, inner_sum, inner_blockOffDiagonal]
  change D = Q
  apply eq_of_hermite_parity_entries b hD (sum_blockOffDiagonal_selfAdjoint e o M)
  · intro j k
    rw [hEven, hinner]
    simp [hoe]
  · intro j k
    rw [hOdd, hinner]
    simp [heo]
  · intro j t
    have horth : ⟪b (2 * j), b (2 * t + 1)⟫_ℂ = 0 :=
      b.orthonormal.inner_eq_zero (by omega)
    rw [hCross, hinner, horth, zero_add]
    simp only [hee, hoo, hoe, inner_zero_left, add_zero]
    by_cases hs : evenHermiteBlock j = oddHermiteBlock t
    · let s := evenHermiteBlock j
      have hs₁ : s = oddHermiteBlock t := hs
      rw [Finset.sum_eq_single s]
      · rw [ite_eq_left (show s = evenHermiteBlock j from rfl), ite_eq_left hs₁]
        have hph : hermiteEvenPhysical s ((j + 1) / 3) := by
          change 1 ≤ 3 * ((j + 1) / 3) + (j + 1) % 3
          omega
        have hj : hermiteEvenIndex s ((j + 1) / 3) = j := by
          change 3 * ((j + 1) / 3) + (j + 1) % 3 - 1 = j
          omega
        have ht : hermiteOddIndex s (t / 3) = t := by
          rw [hs₁]
          change 3 * (t / 3) + t % 3 = t
          omega
        rw [show M s = weightedHermiteCross s U from rfl, weightedHermiteCross_entry s U hU]
        have hentry := hermiteThreeAngleEntry_selected s ((j + 1) / 3) (t / 3) hph
        rw [hj, ht] at hentry
        rw [hentry]
        ring
      · intro r _ hr
        simp [show r ≠ evenHermiteBlock j from hr]
      · simp
    · rw [hermiteThreeAngleEntry_off_residue j t (mt (hermiteSamePhysicalBlock j t).mpr hs)]
      rw [Finset.sum_eq_zero]
      · simp
      · intro s _
        by_cases h : s = evenHermiteBlock j
        · simp [h, hs]
        · simp [h]

end C112

end
