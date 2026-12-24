/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mobius.Integer
public import LeanPool.OrdinaryChowla.Patterns
public import LeanPool.OrdinaryChowla.Periodic
public import Mathlib.Analysis.Complex.Basic

/-! # Consequences of the shift correlation theorem -/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla

theorem ShiftChowla.periodic (h : ShiftChowla) : PeriodicChowla :=
  mean_shift_mul_periodic h

theorem PeriodicChowla.shifts (h : PeriodicChowla) : ShiftChowla := by
  intro s hs
  simpa only [one_mul] using h s hs (fun _ => 1) 1 Nat.one_pos (fun _ => rfl)

theorem ShiftChowla.affine (h : ShiftChowla) : AffineChowla :=
  affine_of_periodic h.periodic

theorem shiftChowla_iff_integerAffineChowla : ShiftChowla ↔ IntegerAffineChowla :=
  ⟨fun h => int_affine_of_affine h.affine, fun h =>
    (periodic_of_affine (affine_of_int_affine h)).shifts⟩

/-- Passage from periodic real to periodic complex weights. -/
theorem PeriodicOrthogonal.complex {f : ℕ → ℝ} (h : PeriodicOrthogonal f)
    (c : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, c (i + 1) * (f (i + 1) : ℂ)) / (N : ℂ)) atTop (𝓝 0) := by
  have hr := h (fun n => (c n).re) d hd (fun n => congrArg Complex.re (hc n))
  have hi := h (fun n => (c n).im) d hd (fun n => congrArg Complex.im (hc n))
  have hr' := (Complex.continuous_ofReal.tendsto _).comp hr
  have hi' := (Complex.continuous_ofReal.tendsto _).comp hi
  have hlim := hr'.add (hi'.mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards with n
  simp only [Function.comp_apply, mean, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_mul, div_mul_eq_mul_div, ← add_div,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm _ _ Complex.I, ← add_mul, Complex.re_add_im]

end Chowla
