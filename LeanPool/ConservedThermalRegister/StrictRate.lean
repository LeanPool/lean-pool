/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.UnboundedBlocks
public import LeanPool.ConservedThermalRegister.U3.Projection

/-! # Strict uniform rate bound for the native C200 conserved charge -/

@[expose] public section

namespace C200.Entropy.Pulse
open Finset Code
noncomputable section

/-- A deterministic coarsening cannot increase entropy, including zero probability atoms. -/
theorem push_entropy_le {A B : Type*} [Fintype A] [Fintype B] {P : A → ℝ} (h : ∀ x, 0 ≤ P x)
    (f : A → B) : H (push P f) ≤ H P := by
  unfold H
  rw [push_mean P f (fun y => -Real.log (push P f y))]
  apply sum_le_sum; intro x _
  rcases (h x).eq_or_lt with hx | hx
  · simp [← hx]
  · apply mul_le_mul_of_nonneg_left _ hx.le
    exact neg_le_neg (Real.log_le_log hx (atom_le_push h f x))

private theorem emit_drop {A : Type*} [Fintype A] (d : ℕ) (s : A → ℤ) (P : A → ℝ)
    (pn : ∑ a, P a = 1) : push (iidCharge (d + 1) s P) (U3.drop d) = iidCharge d s P := by
  classical
  funext z
  unfold push iidCharge
  have outer (g : U3.G (d + 1)) :
    (if U3.drop d g = z then
        (∑ x : Fin (d + 1) → A, if U3.Q (fun i => s (x i)) = g then ∏ i, P (x i) else 0)
      else 0) =
      ∑ x : Fin (d + 1) → A,
        if U3.Q (fun i => s (x i)) = g then
          (if U3.drop d (U3.Q (fun i => s (x i))) = z then ∏ i, P (x i) else 0)
        else 0 :=
    by
    by_cases eq : U3.drop d g = z
    · rw [ite_eq_left eq]; apply sum_congr rfl; intro x _; split <;> simp_all
    · rw [ite_eq_right eq]; symm; apply sum_eq_zero; intro x _; split <;> simp_all
  trans
    ∑ g : U3.G (d + 1),
      ∑ x : Fin (d + 1) → A,
        if U3.Q (fun i => s (x i)) = g then
          (if U3.drop d (U3.Q (fun i => s (x i))) = z then ∏ i, P (x i) else 0)
        else 0
  · apply sum_congr rfl; intro g _; rw [← outer]
    split_ifs
    · apply sum_congr rfl; intro x _; split_ifs <;> rfl
    · rfl
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, U3.drop_Q]
  rw [←
    Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => A))
      (fun x : Fin (d + 1) → A =>
        if U3.Q (fun i => s (x i.succ)) = z then ∏ i, P (x i) else 0),
    Fintype.sum_prod_type]
  have row (a : A) (y : Fin d → A) :
    (if U3.Q (fun i => s ((Fin.cons (α := fun _ : Fin (d + 1) => A) a y) i.succ)) = z then
        ∏ i : Fin (d + 1), P ((Fin.cons (α := fun _ : Fin (d + 1) => A) a y) i)
      else 0) =
      P a * (if U3.Q (fun i => s (y i)) = z then ∏ i, P (y i) else 0) :=
    by simp [Fin.prod_univ_succ, mul_ite]
  simp only [Fin.consEquiv_apply]
  trans
    ∑ a : A, P a * (∑ y : Fin d → A, if U3.Q (fun i => s (y i)) = z then ∏ i, P (y i) else 0)
  · apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro y _
    exact row a y
  · rw [← sum_mul, pn, one_mul]

/-- Dropping the first site is a deterministic observation of the true deeper charge. -/
theorem register_projection (d : ℕ) {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) :
    push (registerLaw (d + 1) q) (U3.drop d) = registerLaw d q :=
  by
  rw [← signed_charge_eq (d := d + 1) (le_refl _) hq qn, ←
    signed_charge_eq (d := d + 1) (Nat.le_succ _) hq qn]
  exact emit_drop _ _ _ (period_one _ hq qn)

/-- Entropy is monotone in spatial depth for the unbounded native experiment. -/
theorem register_mono {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) :
    Monotone (fun d => H (registerLaw d q)) :=
  by
  apply monotone_nat_of_le_succ
  intro d
  rw [← register_projection d hq qn]
  exact push_entropy_le (iidCharge_nonneg _ (period_nonneg hq)) _

/-- There is a fixed strictly positive loss from one full bit per site, at every sufficiently
large length of the actual integer-valued experiment. Natural logarithms are used. -/
theorem strict_native_rate {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) {M : ℝ}
    (m : HasSum (fun z : ℤ => q z * (|(z : ℝ)| + 1)) M) {c : ℝ} (hc : 0 ≤ c)
    (floor : ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖) :
    ∃ δ : ℝ,
      0 < δ ∧ ∃ K : ℕ, ∀ d : ℕ, K ≤ d → H (registerLaw d q) ≤ (d : ℝ) * (Real.log 2 - δ) :=
  by
  obtain ⟨n, pn, ε, pe, all⟩ := strict_multiples hq qn m hc floor
  let e := min ε (Real.log 2 / 2)
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have se : 0 < e := lt_min pe (by positivity)
  have ge : 0 ≤ Real.log 2 - e := by dsimp [e]; linarith [min_le_right ε (Real.log 2 / 2)]
  obtain ⟨K, bound⟩ := exists_nat_gt ((n : ℝ) * (Real.log 2 - e) / (e / 2))
  refine ⟨e / 2, by positivity, K, ?_⟩
  intro d hd
  let k := d / n + 1
  have kp : 0 < k := Nat.succ_pos _
  have low : d ≤ k * n := by
    dsimp [k]; rw [Nat.succ_mul]; rw [Nat.mul_comm (d / n) n]
    have := Nat.div_add_mod d n; have := Nat.mod_lt d pn; omega
  have high : k * n ≤ d + n := by
    dsimp [k]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have a := (register_mono hq qn low).trans (all k kp)
  have le1 : ((k * n : ℕ) : ℝ) * (Real.log 2 - ε) ≤ ((k * n : ℕ) : ℝ) * (Real.log 2 - e) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _) (Nat.cast_nonneg _)
  have le2 : ((k * n : ℕ) : ℝ) * (Real.log 2 - e) ≤ ((d : ℝ) + n) * (Real.log 2 - e) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast high) ge
  have small : (n : ℝ) * (Real.log 2 - e) ≤ (d : ℝ) * (e / 2) :=
    by
    rw [← div_le_iff₀ (half_pos se)]
    exact bound.le.trans (by exact_mod_cast hd)
  exact a.trans (le1.trans (le2.trans (by nlinarith)))
end
end C200.Entropy.Pulse
