/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.PrimitiveMinors
import Mathlib.Tactic.ReduceModChar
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Coordinate projections on rational subspaces -/

public section
namespace ExponentialGraph
open Matrix Finset

/-- Some `dim V` coordinates determine all the vectors in `V`. -/
theorem exists_coordinate_projection {F ι : Type*} [Field F] [Finite ι]
    (V : Submodule F (ι → F)) : ∃ s : Finset ι, s.card = Module.finrank F V ∧
      ∀ v ∈ V, (∀ i ∈ s, v i = 0) → v = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let r := Module.finrank F V
  let B := Module.finBasis F V
  let T : Matrix ι (Fin r) F := Matrix.of fun i j ↦ (B j : ι → F) i
  have hT : Function.Injective T.mulVec := by
    intro x y h
    apply B.equivFun.symm.injective
    apply Subtype.ext
    have he (c : Fin r → F) : (B.equivFun.symm c : ι → F) = T.mulVec c := by
      rw [B.equivFun_symm_apply]
      funext i
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, T, Matrix.of_apply, mul_comm]
      rfl
    rw [he, he, h]
  obtain ⟨f, hf⟩ := T.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hT)
  let A := LinearMap.toMatrix' f
  have hAT : A * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hf
    simpa [A, LinearMap.toMatrix'_comp] using h
  -- Cauchy–Binet for the transpose gives a nonzero minor of T.
  have hDT : ∃ p : Fin r → ι, (T.submatrix p id).det ≠ 0 := by
    by_contra! hh
    have h := det_rectangular_product Tᵀ Aᵀ
    have h' : Tᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAT, Matrix.transpose_one]
    rw [h', Matrix.det_one] at h
    have he (p : Fin r → ι) : (Tᵀ.submatrix id p).det = 0 := by
      rw [← Matrix.transpose_submatrix, Matrix.det_transpose, hh]
    simp [he] at h
  obtain ⟨p, hp⟩ := hDT
  have hp' : Function.Injective p := by
    intro i j hij
    by_contra hne
    apply hp
    exact Matrix.det_zero_of_row_eq hne (funext fun l ↦ congrArg (fun a ↦ T a l) hij)
  refine ⟨univ.image p, by rw [Finset.card_image_of_injective _ hp']; simp [r], ?_⟩
  intro v hv hz
  let c := B.equivFun ⟨v, hv⟩
  have hvc : v = T.mulVec c := by
    have h := B.equivFun.symm_apply_apply ⟨v, hv⟩
    rw [B.equivFun_symm_apply] at h
    have h' := congrArg Subtype.val h
    funext i
    have hi := congrFun h' i
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, T, Matrix.of_apply, mul_comm, c] using hi.symm
  have hc : (T.submatrix p id).mulVec c = 0 := by
    funext i
    change T.mulVec c (p i) = 0
    rw [← hvc]
    exact hz (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have he : c = 0 := (Matrix.mulVec_injective_of_det_ne_zero hp) (hc.trans (Matrix.mulVec_zero
    _).symm)
  rw [hvc, he, Matrix.mulVec_zero]

end ExponentialGraph
