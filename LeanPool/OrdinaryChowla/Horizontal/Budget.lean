/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Pull
public import LeanPool.OrdinaryChowla.Horizontal.Bucket
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # A single log-complexity budget for all horizontal losses -/

@[expose] public noncomputable section

open OAI.Erdos3 Real
namespace Chowla.Horizontal

/-- Step bound after slowing the filtration for a horizontal reduction. -/
def step (s A : ℕ) := s * (s * (s + A + 1) + 1)

/-- Mesh size used when freezing the horizontal factor. -/
def δ (p : ℝ) := exp (-(6 * (p + 1)))

/-- Accuracy required of the frozen approximation. -/
def err (p : ℝ) := exp (-(3 * (p + 1)))

/-- Logarithmic bound governing the size of the partition. -/
def base (t : ℕ) (p : ℝ) : ℝ := (⌈freezeCost t⌉₊ : ℝ) + p + 6 * (p + 1)

/-- Number of parts allocated to the frozen approximation. -/
def parts (t : ℕ) (p : ℝ) := ⌈exp (base t p)⌉₊

/-- Total complexity allowance for the observable and the partition. -/
def cost (a t : ℕ) (p : ℝ) : ℝ :=
  obsCost a p + ((⌈freezeCost t⌉₊ : ℝ) + 12 * (p + 1))

variable {p q : ℝ} {a t : ℕ}

theorem parts_pos (t : ℕ) (p : ℝ) : 0 < parts t p := one_le_ceil_exp _

theorem parts_bound (t : ℕ) (p : ℝ) :
    freezeCost t * exp p ≤ δ p * parts t p := by
  have hb : freezeCost t ≤ exp (⌈freezeCost t⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (by linarith [Real.add_one_le_exp (⌈freezeCost t⌉₊ : ℝ)])
  calc
    _ ≤ exp (⌈freezeCost t⌉₊ : ℝ) * exp p :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = δ p * exp (base t p) := by
      unfold δ base
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le

theorem err_eq (p : ℝ) : exp (3 * (p + 1)) * δ p = err p := by
  unfold δ err
  rw [← exp_add]
  congr 1
  ring

theorem err_bound (hp : 0 ≤ p) : 4 * exp p * err p ≤ 1 := by
  have hh : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    _ ≤ exp 3 * exp p * err p := by unfold err; gcongr
    _ ≤ _ := by
      unfold err
      rw [← exp_add, ← exp_add, Real.exp_le_one_iff]
      linarith

theorem cost_lower (hp : 0 ≤ p) (hc : cost a t p ≤ q) :
    obsCost a p ≤ q ∧ base t p + 1 + 1 + p + 3 * (p + 1) ≤ q := by
  have ho : 0 ≤ obsCost a p := by unfold obsCost kernelCost; positivity
  unfold cost at hc
  unfold base
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ⌈freezeCost t⌉₊]

theorem price (hp : 0 ≤ p) (hc : cost a t p ≤ q)
    {M : ℕ} (hM : (M : ℝ) ≤ exp (3 * (p + 1))) :
    p ≤ q ∧ (M : ℝ) * exp p ≤ exp q ∧ 2 * exp p * (parts t p * M : ℕ) ≤ exp q := by
  have hc' := (cost_lower hp hc).2
  have hb : 0 ≤ base t p := by unfold base; positivity
  have hJ := ceil_exp_le_exp_add_one hb
  refine ⟨by linarith, ?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_right hM (exp_pos p).le).trans
    rw [← exp_add, exp_le_exp]
    linarith
  · have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Nat.cast_mul]
    unfold parts
    calc
      _ ≤ exp 1 * exp p * (exp (base t p + 1) * exp (3 * (p + 1))) := by gcongr
      _ ≤ _ := by rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]; linarith

theorem uniform_cost (a t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cost a t p ≤ (p + C) ^ C := by
  let P : Polynomial ℕ := Polynomial.X + 1
  let B := 8 * P
  let C := Polynomial.X + (B + Polynomial.C a) ^ a + (B + 2) ^ 2 + (4 * P + 3) ^ 11
  obtain ⟨N, hN, h⟩ := exists_natPolynomial_eval_budget
    (C + (Polynomial.C ⌈freezeCost t⌉₊ + 12 * P))
  exact ⟨N, hN, fun p hp => by
    simpa [cost, obsCost, kernelCost, P, B, C, Polynomial.eval₂_pow] using h p hp⟩

end Chowla.Horizontal
