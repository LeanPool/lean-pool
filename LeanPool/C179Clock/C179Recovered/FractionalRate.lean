/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith

/-! DRE7 §3. Prove both the universal-offset transfer and the exact signed
sum at a fixed paired cell support, including nonvanishing at q=2. The
function-field/Kummer proof that *different* supports are independent is not here. -/

@[expose] public section

namespace A62U5.Verify
open Matrix
open scoped BigOperators

theorem pencil_trivial_kernel {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (U V : Matrix (I ⊕ I) I F) (hfull : (fromCols U V).det ≠ 0)
    (α β : F) (hne : α ≠ 0 ∨ β ≠ 0) (v : I → F)
    (hk : (α • U + β • V) *ᵥ v = 0) : v = 0 := by
  have hz : (fromCols U V) *ᵥ Sum.elim (α • v) (β • v) = 0 := by
    rw [fromCols_mulVec_sumElim, mulVec_smul, mulVec_smul]
    simpa only [add_mulVec,smul_mulVec] using hk
  have h := Matrix.eq_zero_of_mulVec_eq_zero hfull hz
  funext i
  rcases hne with ha | hb
  · exact (mul_eq_zero.mp (congrFun h (.inl i))).resolve_left ha
  · exact (mul_eq_zero.mp (congrFun h (.inr i))).resolve_left hb

/-- All shifts h are tested *after* the positive/negative concatenation
has full rank; no offset is folded into the Galois coefficient field. -/
theorem expShift_trivial_kernel {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix (I ⊕ I) I ℝ) (hfull : (fromCols U V).det ≠ 0)
    (h : ℝ) (v : I → ℝ)
    (hk : ((Real.exp h / 2) • U + (Real.exp (-h) / 2) • V) *ᵥ v = 0) : v = 0 :=
  pencil_trivial_kernel U V hfull _ _ (Or.inl (by positivity)) v hk

/-- Complete sum over all orientations of the p pairs of one support.
Global determinant sign is immaterial; reversing one pair contributes a minus. -/
theorem swap_orbit_factor {I F : Type*} [Fintype I] [DecidableEq I] [Field F] (x y : I → F) :
    (∑ s : I → Bool, ∏ i, if s i then x i/y i else -(y i/x i)) =
    ∏ i, (x i/y i-y i/x i) := by
  classical
  have he := Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i (s : Bool) => if s then x i/y i else -(y i/x i))
  simpa [Fintype.sum_bool, sub_eq_add_neg, add_comm] using he.symm

theorem positive_swap_orbit_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (x y : I → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hne : ∀ i, x i ≠ y i) :
    (∑ s : I → Bool, ∏ i, if s i then x i/y i else -(y i/x i)) ≠ 0 := by
  rw [swap_orbit_factor,Finset.prod_ne_zero_iff]
  intro i _
  apply sub_ne_zero.mpr
  intro he
  have he' := (div_eq_div_iff (hy i).ne' (hx i).ne').mp he
  exact hne i (by nlinarith [hx i, hy i, sq_nonneg (x i-y i)])


end A62U5.Verify
