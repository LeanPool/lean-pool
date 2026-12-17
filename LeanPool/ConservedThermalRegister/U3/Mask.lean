/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Address
public import Mathlib.Tactic.Abel
public import LeanPool.ConservedThermalRegister.U3.Columns

/-! # U3 Mask -/

@[expose] public section
namespace U3
open Finset
/-- Product mass of the switch bits conditional on the full vector of column flags. -/
def maskP {d : ℕ} (flag b : Fin d → Bool) : ℚ := ∏ i, switchP (flag i) (b i)
/-- The common mass of the switch vectors allowed by the flags, with each flagged site
contributing a factor of one half. -/
def maskCap {d : ℕ} (flag : Fin d → Bool) : ℚ := ∏ i, cap (flag i)

theorem mask_prob_bound {d : ℕ} (flag b : Fin d → Bool) :
    0 ≤ maskP flag b ∧ maskP flag b ≤ maskCap flag := by
  exact ⟨prod_nonneg (fun i _ => (switch_probability _ _).1),
         prod_le_prod₀ (fun i _ => (switch_probability _ _).1)
           (fun i _ => (switch_probability _ _).2.1)⟩

theorem mask_normalized {d : ℕ} (flag : Fin d → Bool) : ∑ b, maskP flag b = 1 := by
  classical
  unfold maskP
  rw [← Fintype.prod_sum]
  simp only [(switch_probability _ false).2.2, prod_const_one]

theorem mask_uniform_on_support {d : ℕ} (flag b : Fin d → Bool) :
    maskP flag b = if ∀ i, flag i = false → b i = false then maskCap flag else 0 := by
  classical
  split
  next h =>
    apply prod_congr rfl
    intro i _
    cases hi : flag i
    · simp [h i hi, switchP, cap]
    · cases b i <;> rfl
  next h =>
    push Not at h
    obtain ⟨i, hi, hb⟩ := h
    apply prod_eq_zero (i := i) (mem_univ _)
    cases h' : b i <;> simp_all [switchP]

theorem mask_shifted_atom {d : ℕ} (flag : Fin d → Bool) (h : G d) (g : G d) :
    (∑ b, if h + addr b = g then maskP flag b else 0) =
      maskP flag ((Equiv.ofBijective addr (addr_bijective d)).symm (g - h)) := by
  classical
  let e := Equiv.ofBijective addr (addr_bijective d)
  let k := e.symm (g - h)
  have ha : addr k = g - h := e.apply_symm_apply _
  have ih (b : Fin d → Bool) : h + addr b = g ↔ b = k := by
    constructor
    · intro h'; apply addr_injective d; rw [ha]; abel_nf at h' ⊢; grind
    · rintro rfl; rw [ha]; abel
  simp only [ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem mask_decision {d : ℕ} (flag : Fin d → Bool) (h : G d) (D : G d → ℚ)
    (hD : ∀ z, 0 ≤ D z) (L : ℚ) (hL : ∑ z, D z ≤ L) :
    (∑ b, maskP flag b * D (h + addr b)) ≤ maskCap flag * L := by
  classical
  calc
    _ ≤ ∑ b, maskCap flag * D (h + addr b) :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (mask_prob_bound flag b).2 (hD _))
    _ = maskCap flag * (∑ z, D z) := by
      rw [← mul_sum]
      exact congrArg _ (((Equiv.addLeft h).bijective.comp (addr_bijective d)).sum_comp D)
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (prod_nonneg (fun i _ => by
      cases h : flag i <;> norm_num [cap]))

end U3
