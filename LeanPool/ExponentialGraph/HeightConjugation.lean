/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.HeightExtension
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
import Mathlib.Tactic.TypeStar

/-! # Invariance under embeddings for the normalized height -/

public section
namespace ExponentialGraph
open NumberField IntermediateField

/-- The logarithmic height is unchanged by a field isomorphism. -/
theorem logHeight_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) (x : K) : Height.logHeight₁ (e x) = Height.logHeight₁ x := by
  let : Algebra K L := e.toRingHom.toAlgebra
  let E := LinearEquiv.ofBijective (Algebra.linearMap K L) (show Function.Bijective e from
    e.bijective)
  have h : Module.finrank K L = 1 := E.finrank_eq.symm.trans (Module.finrank_self K)
  have hx := logHeight_algebraMap (K := K) (L := L) x
  rw [h, Nat.cast_one, one_mul] at hx
  exact hx

/-- The image of the simple intermediate field under an embedding is the
simple field of the image element, and their normalized heights agree. -/
theorem absLogHeight_algHom {K : Type*} [Field K] [NumberField K]
    (φ : K →ₐ[ℚ] ℂ) (x : K) :
    NumberField.absLogHeight₁ (φ x) = Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) := by
  let S := ℚ⟮x⟯
  let T := ℚ⟮φ x⟯
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral ℚ (φ x) := hx.map φ
  let : FiniteDimensional ℚ S := adjoin.finiteDimensional hx
  let : FiniteDimensional ℚ T := adjoin.finiteDimensional hz
  let : NumberField S := {}
  let : NumberField T := {}
  have hST : S.map φ = T := by
    change (adjoin ℚ ({x} : Set K)).map φ = adjoin ℚ ({φ x} : Set ℂ)
    rw [adjoin_map, Set.image_singleton]
  let e : S ≃ₐ[ℚ] T := (S.equivMap φ).trans (IntermediateField.equivOfEq hST)
  let y := AdjoinSimple.gen ℚ x
  have he : e y = AdjoinSimple.gen ℚ (φ x) := rfl
  have heh := logHeight_ringEquiv e.toRingEquiv y
  change Height.logHeight₁ (e y) = Height.logHeight₁ y at heh
  rw [he] at heh
  have hdeg := e.toLinearEquiv.finrank_eq
  have hmap : (algebraMap S K) y = x := rfl
  have hsc := logHeight_algebraMap (K := S) (L := K) y
  rw [hmap] at hsc
  have hk : (Module.finrank ℚ K : ℝ) = (Module.finrank ℚ S : ℝ) * (Module.finrank S K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ S K).symm
  have hrel : 0 < Module.finrank S K := Module.finrank_pos
  have hrel' : (Module.finrank S K : ℝ) ≠ 0 := by exact_mod_cast hrel.ne'
  have h := absLogHeight_eq_simple ⟨φ x, hz⟩
  change NumberField.absLogHeight₁ (φ x) = Height.logHeight₁ (AdjoinSimple.gen ℚ (φ x)) /
    (Module.finrank ℚ T : ℝ) at h
  rw [h, heh, ← hdeg, hsc, hk]
  field_simp

/-- In particular every complex embedding of a tuple field has the same
absolute height on each of its coordinates as the displayed embedding. -/
theorem coordinate_height_embedding {n : ℕ} (γ : AlgebraicTuple n)
    (φ : tupleField γ →ₐ[ℚ] ℂ) (j : Vars n) :
    NumberField.absLogHeight₁ (φ (coordinate γ j)) = NumberField.absLogHeight₁ (γ j : ℂ) := by
  rw [absLogHeight_algHom, logHeight_coordinate_eq]
  have hp := tupleDegree_pos γ
  have hn : (tupleDegree γ : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change (tupleDegree γ : ℝ) * _ / (tupleDegree γ : ℝ) = _
  exact mul_div_cancel_left₀ _ hn

end ExponentialGraph
