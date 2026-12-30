/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.MeanSquare
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A finite Mellin grid with an exact partition of unity -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

/-- Equally spaced frequency node indexed by `j`. -/
def node (m j : ℕ) : ℝ := 256 * π * j / m

variable {m k l : ℕ}

private theorem node_eval (m k l j : ℕ) :
    osc (time (k, l)) (node m j) =
      (Complex.exp (2 * (π : ℂ) * Complex.I / m) ^ k /
       Complex.exp (2 * (π : ℂ) * Complex.I / m) ^ l) ^ j := by
  rw [osc, node, time, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_sub, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem node_sum (hk : k < m) (hl : l < m) :
    (∑ j ∈ range m, osc (time (k, l)) (node m j)) =
      if k = l then (m : ℂ) else 0 := by
  by_cases h : k = l
  · simp [time, h, osc]
  rw [ite_eq_right h]
  simp_rw [node_eval]
  let z := Complex.exp (2 * (π : ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hne : z ^ k / z ^ l ≠ 1 :=
    fun he => h (hz.pow_inj hk hl ((div_eq_one_iff_eq
      (pow_ne_zero l (Complex.exp_ne_zero _))).mp he))
  have hp : (z ^ k / z ^ l) ^ m = 1 := by
    rw [div_pow, pow_right_comm z k m, pow_right_comm z l m, hz.pow_eq_one]
    simp
  exact (mul_eq_zero.mp ((geom_sum_mul (z ^ k / z ^ l) m).trans
    (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hne)

theorem node_sum_dual (hk : k < m) (hl : l < m) :
    wave m (node m k - node m l) = if k = l then (m : ℂ) else 0 := by
  rw [← node_sum hk hl]
  refine sum_congr rfl fun j _ => ?_
  rw [osc, osc, node, node, node, time]
  congr 1
  push_cast
  ring

theorem node_kernel (hk : k < m) (hl : l < m) :
    fejer m (node m k - node m l) = if k = l then (m : ℝ) ^ 2 else 0 := by
  rw [fejer, node_sum_dual hk hl]
  split <;> simp

theorem kernel_sum (m : ℕ) (x : ℝ) :
    (∑ j ∈ range m, fejer m (x - node m j)) = (m : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← grid_sum_osc, osc_sub]
  rw [sum_comm, grid, sum_product]
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, ∑ j ∈ range m, osc (time (k, l)) x *
        conj (osc (time (k, l)) (node m j))) = (m : ℂ) := by
    rw [sum_eq_single_of_mem k hk, ← mul_sum, ← map_sum,
      node_sum (mem_range.mp hk) (mem_range.mp hk)]
    · simp [time, osc]
    intro l hl hne
    rw [← mul_sum, ← map_sum, node_sum (mem_range.mp hk) (mem_range.mp hl)]
    simp [Ne.symm hne]
  rw [sum_congr rfl he, sum_const, card_range]
  simp [nsmul_eq_mul, sq]

theorem coeff_energy (m : ℕ) (w : ℕ → ℂ) (hw : ∀ j ∈ range m, ‖w j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series (range m) w (node m) (time z)‖ ^ 2 ≤ (m : ℝ) ^ 3 := by
  refine (grid_norm_sq_le m hw (node m)).trans ?_
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, fejer m (node m k - node m l)) = (m : ℝ) ^ 2 := by
    rw [sum_eq_single_of_mem k hk, node_kernel (mem_range.mp hk) (mem_range.mp hk)]
    · simp
    intro l hl hne
    rw [node_kernel (mem_range.mp hk) (mem_range.mp hl), ite_eq_right hne.symm]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Chowla.Mellin
