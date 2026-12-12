/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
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

/-! # Integral coordinates for a rational evaluation map -/

public section
namespace ExponentialGraph
open Matrix Finset
open scoped nonZeroDivisors

/-- A finite family in a rational vector space factors through a surjective
map of integral lattices. Its integral coordinate basis remains independent
over `ℚ`. -/
theorem exists_integral_presentation {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℚ V]
    (u : J → V) : ∃ (r : ℕ) (b : Fin r → V) (A : Matrix (Fin r) J ℤ),
      LinearIndependent ℚ b ∧ Function.Surjective A.mulVec ∧
      (∀ j, u j = ∑ i, (A i j : ℚ) • b i) := by
  classical
  let G := Submodule.span ℤ (Set.range u)
  let v : J → G := fun j ↦ ⟨u j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hs : Submodule.span ℤ (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective G.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have : Module.IsTorsionFree ℤ V := .trans_faithfulSMul ℤ ℚ V
  have : Module.IsTorsionFree ℤ G := inferInstance
  obtain ⟨r, B⟩ := Module.basisOfFiniteTypeTorsionFree hs
  let b : Fin r → V := fun i ↦ (B i).val
  let A : Matrix (Fin r) J ℤ := fun i j ↦ B.repr (v j) i
  have hbZ : LinearIndependent ℤ b := B.linearIndependent.map' G.subtype
    (LinearMap.ker_eq_bot.mpr G.subtype_injective)
  have hbQ : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff] at hbZ ⊢
    intro c hc j
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ c
    choose z hz using hD
    have heq (i : Fin r) : (z i : ℚ) = (D.val : ℚ) * c i := by
      exact hz i
    have hzsum : ∑ i, z i • b i = 0 := by
      simp only [← Int.cast_smul_eq_zsmul ℚ, heq, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have h0 := hbZ z hzsum j
    have hD0 : (D.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero D.property
    apply (mul_eq_zero.mp ((heq j).symm.trans (by rw [h0, Int.cast_zero]))).resolve_left hD0
  refine ⟨r, b, A, hbQ, ?_, ?_⟩
  · intro w
    let y : G := ∑ i, w i • B i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (show y ∈ Submodule.span ℤ (Set.range v) by rw [hs]; trivial)
    refine ⟨c, ?_⟩
    ext i
    have h' := congrArg (fun x : G ↦ B.repr x i) hc
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      B.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, y, mul_one] at h'
    simpa only [Matrix.mulVec, dotProduct, A, mul_comm] using h'
  · intro j
    have h := congrArg (fun y : G ↦ G.subtype y) (B.sum_repr (v j))
    change G.subtype (∑ i, B.repr (v j) i • B i) = G.subtype (v j) at h
    simp only [map_sum, map_smul] at h
    change (∑ i, B.repr (v j) i • ((B i : G) : V)) = u j at h
    simpa only [← Int.cast_smul_eq_zsmul ℚ, b, A] using h.symm

end ExponentialGraph
