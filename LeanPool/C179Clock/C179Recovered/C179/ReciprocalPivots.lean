/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.PrivateRows
public import Mathlib.Tactic.LinearCombination

/-! # Reciprocal Pivots

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Matrix
variable {K : Type*} [Field K]
theorem two_reciprocal_rows {x y u v : K}
    (sep : x * y⁻¹ ≠ y * x⁻¹) (hx : x * u + x⁻¹ * v = 0)
    (hy : y * u + y⁻¹ * v = 0) : u = 0 ∧ v = 0 := by
  have hn := sub_ne_zero.mpr sep
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination y⁻¹*hx-x⁻¹*hy
  · apply (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination x*hy-y*hx
theorem spike_det (u : Rows → K)
    (h01 : u 0 * (u 1)⁻¹ ≠ u 1 * (u 0)⁻¹)
    (h23 : u 2 * (u 3)⁻¹ ≠ u 3 * (u 2)⁻¹) :
    Matrix.det (n := Rows) (fun r => spike r (u r)) ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hr (i : Rows) := congrFun hm i
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3
  simp only [mulVec, dotProduct, spike, Fin.isValue, cons_val', cons_val_fin_one,
    cons_val_zero, Fin.sum_univ_four, neg_mul, cons_val_one, cons_val, zero_mul, add_zero,
    Pi.zero_apply, zero_add] at r0 r1 r2 r3
  obtain ⟨h0,h1⟩ := two_reciprocal_rows h01 (u := v 0) (v := v 1) (by linear_combination -r0) r1
  obtain ⟨h2,h3⟩ := two_reciprocal_rows h23 (u := v 2) (v := v 3) (by linear_combination -r2) r3
  apply hv; funext i; fin_cases i <;> assumption
end C179
