/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeHighTupleGeometry
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14OriginalHighLowTupleGate

/-! # Eq14 Native High Tuple Cost -/

public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace C181Broader

/-- Finite all-high part of Appendix B (47): raw layer-cake cost minus
the sum of true hard charges is nonnegative and bounded by the actual
number of high tuples times log(n+1). -/
theorem eq14_native_high_tuple_cost_difference {I : Type*}
    (ell : I → ℝ) (H : Finset I) (n : ℕ) (R C : ℝ) (hR : 0 < R)
    (h0 : ∀ i, 0 ≤ ell i) (hg : ∀ i, Real.exp (-C * R) ≤ 1 - ell i) :
    let a (i : ↥H) : ℝ := -Real.log (1 - ell i.val) / R
    let q (p : Fin (n + 1) → I) : ℝ := -Real.log (1 - ∏ j, ell (p j))
    let S := eq14NativeHighTupleFinset H n
    let Z := R * ∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)
    0 ≤ Z - ∑ p ∈ S, q p ∧
      Z - ∑ p ∈ S, q p ≤ (H.card : ℝ)^(n + 1) * Real.log (n + 1) := by
  intro a q S Z
  let e := eq14NativeHighTupleEmbedding H n
  let w (p : Fin (n + 1) → ↥H) : ℝ := R * eq14NativeTupleMin a n p - q (e p)
  have h1 (i : I) : ell i < 1 := sub_pos.mp ((Real.exp_pos (-C * R)).trans_le (hg i))
  have hMode (i : ↥H) : 0 ≤ a i ∧ a i ≤ C := eq14_native_mode_depth_bounds hR (h0 i.val) (hg i.val)
  have hCake := eq14_native_tuple_layer_cake a n C (fun i => (hMode i).1) (fun i => (hMode i).2)
  have hw (p : Fin (n + 1) → ↥H) : 0 ≤ w p ∧ w p ≤ Real.log (n + 1) :=
    eq14_native_tuple_charge_near_min ell n R hR h0 h1 (e p)
  have hMap : (∑ p : Fin (n + 1) → ↥H, q (e p)) = ∑ p ∈ S, q p :=
    (Finset.sum_map Finset.univ e q).symm
  have hMul : (∑ p : Fin (n + 1) → ↥H, R * eq14NativeTupleMin a n p) =
      R * (∑ p : Fin (n + 1) → ↥H, eq14NativeTupleMin a n p) :=
    (Finset.mul_sum Finset.univ (fun p => eq14NativeTupleMin a n p) R).symm
  have hEq : (∑ p : Fin (n + 1) → ↥H, w p) = Z - ∑ p ∈ S, q p := by
    change (∑ p : Fin (n + 1) → ↥H, (R * eq14NativeTupleMin a n p - q (e p))) =
      R * (∫ t in Ioc (0 : ℝ) C, (eq14NativeStrictLevelCount a t : ℝ)^(n + 1)) - ∑ p ∈ S, q p
    rw [Finset.sum_sub_distrib, hMul, hCake, hMap]
  have hUpper : (∑ p : Fin (n + 1) → ↥H, w p) ≤ ∑ _p : Fin (n + 1) → ↥H, Real.log (n + 1) :=
    Finset.sum_le_sum (fun p _ => (hw p).2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow] at hUpper
  rw [← hEq]
  exact ⟨Finset.sum_nonneg (fun p _ => (hw p).1), hUpper⟩

end C181Broader
