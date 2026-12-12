/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.PrimitiveMinors
public import Mathlib.NumberTheory.Height.NumberField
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
import Mathlib.Tactic.TypeStar

/-! # Independent rows of the evaluation embedding matrix -/

public section
namespace ExponentialGraph
open Matrix IntermediateField

/-- A finite rationally independent family has a nonsingular square matrix
of evaluations at suitably chosen embeddings into the normal closure. -/
theorem exists_embedding_minor {K I : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] (b : I → K) (hb : LinearIndependent ℚ b) :
    ∃ τ : I → K →ₐ[ℚ] normalClosure ℚ K ℂ,
      (Matrix.of fun i j ↦ τ i (b j) : Matrix I I (normalClosure ℚ K ℂ)).det ≠ 0 := by
  classical
  let L := normalClosure ℚ K ℂ
  let U := hb.linearIndepOn_id.extend (Set.subset_univ (Set.range b))
  let C : Module.Basis U ℚ K := Module.Basis.extend hb.linearIndepOn_id
  let iemb : I → U := fun i ↦ ⟨b i, hb.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩
  have hiemb : Function.Injective iemb := fun i j h ↦ hb.injective (congrArg Subtype.val h)
  let : Finite U := Module.Finite.finite_basis C
  let : Fintype U := Fintype.ofFinite U
  let e : U ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis C).symm.trans (AlgHom.card ℚ K ℂ).symm)
  let E := (normalClosure.algHomEquiv ℚ K ℂ).symm
  let D : Matrix U U L := Matrix.of fun i j ↦ E (e j) (C i)
  have hD : D.det ≠ 0 := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ C e
    have h₁ : (D.map L.val.toRingHom) = Algebra.embeddingsMatrixReindex ℚ ℂ C e := by
      ext i j
      change ((E (e j) (C i) : L) : ℂ) = e j (C i)
      exact congrArg (fun φ : K →ₐ[ℚ] ℂ ↦ φ (C i))
        ((normalClosure.algHomEquiv ℚ K ℂ).apply_symm_apply (e j))
    have hm : L.val.toRingHom D.det = (D.map L.val.toRingHom).det :=
      RingHom.map_det L.val.toRingHom D
    intro hz
    rw [← h₁, ← hm, hz, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact ((map_ne_zero (algebraMap ℚ ℂ)).2 (Algebra.discr_not_zero_of_basis ℚ C)) h
  let B : Matrix I U L := D.submatrix iemb id
  let R : Matrix U I L := D⁻¹.submatrix id iemb
  have hBR : B * R = 1 := by
    have hdd : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD)
    apply Matrix.ext
    intro i j
    change (D * D⁻¹) (iemb i) (iemb j) = (1 : Matrix I I L) i j
    rw [hdd]
    simp only [Matrix.one_apply, hiemb.eq_iff]
  have hsum := det_rectangular_product B R
  rw [hBR, Matrix.det_one] at hsum
  by_contra! hneg
  have hzero (p : I → U) : (B.submatrix id p).det = 0 := by
    have hp := hneg (fun j ↦ E (e (p j)))
    have heq : (B.submatrix id p)ᵀ = (Matrix.of fun i j ↦ E (e (p i)) (b j) : Matrix I I L) := by
      apply Matrix.ext
      intro i j
      change E (e (p i)) (C (iemb j)) = E (e (p i)) (b j)
      rw [Module.Basis.extend_apply_self]
    rwa [← heq, Matrix.det_transpose] at hp
  simp [hzero] at hsum

end ExponentialGraph
