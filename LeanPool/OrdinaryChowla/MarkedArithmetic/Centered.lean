/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Centered -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

/-- Normalized tuple count with the constant term removed. -/
def centered (A : ι → Finset ℕ) (x : ℤ) := ρ A x - 1
/-- Sum over translates of the product of centered counts at the prescribed shifts. -/
def centeredSum (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, centered A (a + t + z k)

omit [Fintype κ] [DecidableEq κ] in
lemma prod_partial (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) (s : Finset κ) :
    ∑ t ∈ range n, ∏ i ∈ s, ρ A (a + t + z i) =
      moment A (fun i : ↥s => z i) a n := by
  apply sum_congr rfl
  intro t _
  rw [← prod_attach, attach_eq_univ]

lemma centered_expansion [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) :
    centeredSum A z a n =
    ∑ s ∈ (univ : Finset κ).powerset,
      (-1 : ℝ) ^ s.card * (moment A (fun i : ↥(univ \ s : Finset κ) => z i) a n - c) := by
  have hzero : ∑ s ∈ (univ : Finset κ).powerset, (-1 : ℝ) ^ s.card = 0 := by
    have he := prod_sub (fun _ : κ => (1 : ℝ)) (fun _ => 1) univ
    simpa using he.symm
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, sub_zero]
  unfold centeredSum centered
  simp only [prod_sub, prod_const_one, mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, prod_partial]

omit [DecidableEq κ] in
lemma centered_estimate [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) {B : ℝ}
    (h : ∀ s : Finset κ, |moment A (fun i : ↥s => z i) a n - c| ≤ B) :
    |centeredSum A z a n| ≤ 2 ^ Fintype.card κ * B := by
  classical
  rw [centered_expansion A z a n c]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset κ).powerset, B := by
      apply sum_le_sum
      intro s _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h _
    _ = _ := by simp

variable [Nonempty κ]

omit [DecidableEq κ] in
theorem Data.centered_upper (h : Data A P U H N) {R K : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2 ^ Fintype.card κ * budget R K n U H N L 1 := by
  classical
  apply centered_estimate A z a n 0
  intro s
  rw [sub_zero, abs_of_nonneg (moment_nonneg ..)]
  apply h.moment_upper _ hL
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _
    (show Fintype.card ↥s ≤ Fintype.card κ by simpa using card_le_univ s)).trans hK

omit [DecidableEq κ] in
theorem Data.centered_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i - z j).natAbs : ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2 ^ Fintype.card κ * budget R K n U H N L P⁻¹ := by
  classical
  apply centered_estimate A z a n n
  intro s
  have hs : Fintype.card ↥s ≤ Fintype.card κ := by simpa using card_le_univ s
  refine h.moment_distinct (hs.trans hR) ?_ hL _
    (hz.comp Subtype.val_injective) (fun i j => hz' i j) a n
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _ hs).trans hK

omit [Fintype κ] [DecidableEq κ] in
lemma centered_abs_pow (A : ι → Finset ℕ) (z : ℤ) (k : ℕ) :
    |centered A z|^k ≤ (ρ A z) ^ k + 1 := by
  have h0 := ρ_nonneg A z
  unfold centered
  by_cases h : 1 ≤ ρ A z
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ zero_le_one) _).trans
      (le_add_of_nonneg_right zero_le_one)
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]
    have he := pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr (not_le.mp h).le))
      (show -(ρ A z - 1) ≤ 1 by linarith only [h0]) k
    rw [one_pow] at he
    exact he.trans (le_add_of_nonneg_left (by positivity))

omit [Fintype κ] [DecidableEq κ] in
theorem Data.centered_pow (h : Data A P U H N)
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, |centered A (a + t)|^k) ≤
      budget k (k * Fintype.card ι) n U H N 0 1 + n := by
  apply (sum_le_sum (s:=range n) (fun t _ => centered_abs_pow A (a + t) k)).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  refine add_le_add ?_ le_rfl
  have he := h.moment_upper (R:=k) (K:=k * Fintype.card ι)
    (κ:=Fin k) (by simp) (by exact le_refl (0 : ℝ)) (fun _ => 0) a n
  simpa only [moment, add_zero, prod_const, card_univ, Fintype.card_fin] using! he

end Chowla.MarkedArithmetic
