/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.ErasureInformation

/-! # U3 Independent Thinning -/

@[expose] public section
namespace U3
open Finset
noncomputable section
/-- The product weight of a mask under independent retention of each report with probability `q`. -/
def flagWeight (q : ℝ) {k : ℕ} (b : Fin k → Bool) : ℝ :=
  ∏ i, if b i then q else 1 - q
/-- Average a survivor-count statistic over all masks with the product retention weights. -/
def thin (q : ℝ) (k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ b : Fin k → Bool, flagWeight q b * v (kept (List.ofFn b))

theorem flag_total (q : ℝ) (k : ℕ) : (∑ b : Fin k → Bool, flagWeight q b) = 1 := by
  classical
  unfold flagWeight; rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then q else 1 - q)]
  simp

theorem actual_thinned_rate {d : ℕ} (p : G d → ℝ) (hn : ∑ z, p z = 1) (q : ℝ) (k : ℕ) :
    finiteMI (taggedWrite p (fun b : Fin k → Bool => flagWeight q b) List.ofFn) / d =
      thin q k (siteRate p) := by
  rw [tagged_information p hn _ (flag_total q k)]; simp only [thin, siteRate, mul_div_assoc',
    sum_div]

theorem thin_step (q : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    thin q (k + 1) v = (1 - q) * thin q k v + q * thin q k (fun j => v (j + 1)) := by
  unfold thin
  rw [sum_report_cons, Fintype.sum_bool]
  simp only [flagWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, kept,
    Bool.false_eq_true, ite_false, ite_true, mul_assoc, ← mul_sum]
  ring

theorem thin_zero (q : ℝ) (v : ℕ → ℝ) : thin q 0 v = v 0 := by
  simp [thin, flagWeight, kept]

theorem thin_geometric (q b : ℝ) (k : ℕ) :
    thin q k (fun j => b ^ j) = (1 - q + q * b) ^ k := by
  induction k with
  | zero => rw [thin_zero]; simp
  | succ k ih =>
    rw [thin_step, show thin q k (fun j => b ^ (j + 1)) = thin q k (fun j => b ^ j) * b by
      simp only [thin, pow_succ, ← mul_assoc, sum_mul], ih, pow_succ]; ring

theorem thinned_increment (q : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    thin q (k + 1) v - thin q k v = q * thin q k (fun j => v (j + 1) - v j) := by
  rw [thin_step]; simp only [thin, mul_sub, sum_sub_distrib]; ring

theorem thinned_strict (q : ℝ) (hq : 0 < q) (hQ : q ≤ 1) (k : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j, v j < v (j + 1)) : thin q k v < thin q (k + 1) v := by
  rw [← sub_pos, thinned_increment]
  apply mul_pos hq
  unfold thin
  apply sum_pos'
  · intro b _; apply mul_nonneg _ (sub_nonneg.mpr (hv _).le)
    exact prod_nonneg fun i _ => by split <;> linarith
  · refine ⟨fun _ => true, mem_univ _, mul_pos ?_ (sub_pos.mpr (hv _))⟩
    simpa only [flagWeight, ite_true, prod_const, card_univ, Fintype.card_fin] using pow_pos hq k

end
end U3
