/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Divisor identities and a first moment without boundary error -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q : ℝ}

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

theorem nu_nonneg (P : Finset ℕ) (j n : ℕ) : 0 ≤ ν P j n :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem weight_nonneg (P U : Finset ℕ) (j n : ℕ) : 0 ≤ weight P U j n :=
  mul_nonneg (nu_nonneg ..) (mul_nonneg (inv_nonneg.mpr (mass_nonneg _))
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem Primes.nu_mul (g : Primes P U Q) {q : ℕ} (hq : q ∈ U) (j n : ℕ) :
    ν P j (q * n) = ν P j n := by
  unfold ν count
  congr 1
  apply sum_congr rfl
  intro v hv
  have hc : (∏ i, (v i : ℕ)).Coprime q := by
    apply Nat.Coprime.prod_left
    intro i _
    apply (Nat.coprime_primes (g.inner _ (v i).property) (g.outer _ hq)).mpr
    exact fun h => disjoint_left.mp g.disjoint (v i).property (h.symm ▸ hq)
  simp only [hc.dvd_mul_left]

theorem reciprocal_tuples (P : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥P, (1 : ℝ) / ((∏ i, (v i : ℕ) : ℕ) : ℝ)) = (mass P) ^ j := by
  simp only [Nat.cast_prod, one_div, ← prod_inv_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin j => fun p : ↥P => ((p : ℕ) : ℝ)⁻¹)]
  simp only [prod_const, card_univ, Fintype.card_fin, mass, one_div]
  rw [sum_coe_sort P (fun p => (p : ℝ)⁻¹)]

/-- On positive arguments the number of multiples never exceeds the
unrounded upper endpoint divided by the divisor. -/
theorem multiples_le (M : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ico 1 M, if d ∣ n then (1 : ℝ) else 0) ≤ (M : ℝ) / d := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (Nat.cast_pos.mpr hd)]
  have hc : ((Ico 1 M).filter fun n => d ∣ n).card ≤ M / d := by
    apply le_trans (b := (Ioc 0 (M / d)).card) _ (by simp)
    apply card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      obtain ⟨hn, hnd⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hnd) hd,
        Nat.div_le_div_right hn₂.le⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

theorem nu_sum_le (hp : ∀ p ∈ P, Nat.Prime p) (j M : ℕ) :
    ∑ n ∈ Ico 1 M, ν P j n ≤ M := by
  unfold ν count
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ (mass P)⁻¹ ^ j * ∑ v : Fin j → ↥P,
          M * ((1 : ℝ) / ((∏ i, (v i : ℕ) : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
      apply sum_le_sum
      intro v _
      rw [← mul_div_assoc, mul_one]
      exact multiples_le _ (prod_pos fun i _ => (hp _ (v i).property).pos)
    _ ≤ M := by
      rw [← mul_sum, reciprocal_tuples, mul_left_comm, ← mul_pow]
      have hm : (mass P)⁻¹ * mass P ≤ 1 := by
        by_cases hz : mass P = 0
        · simp [hz]
        rw [inv_mul_cancel₀ hz]
      have hu := mass_nonneg P
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)

end Chowla.MarkedGraph
