/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.LatticeBox
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Counting the image of an integer coefficient box using a maximal minor -/

public section
namespace ExponentialGraph
open Matrix Finset

/-- A chosen nonzero minor maximizing the absolute value over all column
maps bounds the image of the integer coefficient box. Allowing repeated
columns makes the Cramer replacement map admissible directly. -/
theorem card_matrix_box_image {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℤ) (J : ι → κ) (H : ℕ)
    (hD : (A.submatrix id J).det ≠ 0)
    (hJ : ∀ J' : ι → κ, (A.submatrix id J').det.natAbs ≤ (A.submatrix id J).det.natAbs) :
    ((Finset.Icc (0 : κ → ℤ) (fun _ ↦ (H : ℤ))).image A.mulVec).card ≤
      (A.submatrix id J).det.natAbs * (2 * (Fintype.card κ * H) + 1) ^ Fintype.card ι := by
  classical
  let D := A.submatrix id J
  let Dq : Matrix ι ι ℚ := D.map (Int.castRingHom ℚ)
  let Aq : Matrix ι κ ℚ := A.map (Int.castRingHom ℚ)
  have hDq : Dq.det = (D.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) D).symm
  have hu : IsUnit Dq.det := isUnit_iff_ne_zero.mpr (hDq ▸ (by exact_mod_cast hD : (D.det : ℚ) ≠ 0))
  have hentry (i : ι) (j : κ) : |(Dq⁻¹ * Aq) i j| ≤ 1 := by
    have hev := congrFun (det_smul_inv_mulVec_eq_cramer Dq (Aq.col j) hu) i
    change Dq.det * (Dq⁻¹ * Aq) i j = Dq.cramer (Aq.col j) i at hev
    rw [cramer_apply] at hev
    have hmat : Dq.updateCol i (Aq.col j) = (A.submatrix id (Function.update J i j)).map
      (Int.castRingHom ℚ) := by
      ext a b
      by_cases h : b = i
      · subst b
        simp [Dq, Aq]
      · rw [updateCol_ne h]
        simp [Dq, D, Function.update_of_ne h]
    rw [hmat, hDq] at hev
    have hcast : ((A.submatrix id (Function.update J i j)).map (Int.castRingHom ℚ)).det =
        ((A.submatrix id (Function.update J i j)).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (A.submatrix id (Function.update J i j))).symm
    rw [hcast] at hev
    have hb : |((A.submatrix id (Function.update J i j)).det : ℚ)| ≤ |(D.det : ℚ)| := by
      have hh : ((A.submatrix id (Function.update J i j)).det.natAbs : ℚ) ≤ (D.det.natAbs : ℚ) := by
        exact_mod_cast hJ (Function.update J i j)
      rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact hh
    rw [← hev, abs_mul] at hb
    have hp : 0 < |(D.det : ℚ)| := abs_pos.mpr (by exact_mod_cast hD)
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_one] using hb)
  apply card_lattice_box_le D hD (Fintype.card κ * H)
  intro v hv i
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  have hzI := Finset.mem_Icc.mp hz
  have hmul : (fun j ↦ ((A.mulVec z j : ℤ) : ℚ)) = Aq.mulVec (fun j ↦ (z j : ℚ)) := by
    funext j
    simp [Aq, Matrix.mulVec, dotProduct]
  rw [show D.map (Int.castRingHom ℚ) = Dq from rfl, hmul, mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j : κ, |(Dq⁻¹ * Aq) i j * (z j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, (H : ℚ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hl : (0 : ℤ) ≤ z j := hzI.1 j
      have hh : z j ≤ (H : ℤ) := hzI.2 j
      have hlq : (0 : ℚ) ≤ (z j : ℚ) := by exact_mod_cast hl
      have hhq : (z j : ℚ) ≤ (H : ℚ) := by exact_mod_cast hh
      rw [abs_of_nonneg hlq]
      exact mul_le_of_le_one_left (by positivity) (hentry i j) |>.trans hhq
    _ = _ := by simp [nsmul_eq_mul]

end ExponentialGraph
