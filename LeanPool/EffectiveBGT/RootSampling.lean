/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootRoute

/-! Independent samples for a bounded function. We use a product of
finite sums to keep the size of the sample space explicit. -/

@[expose] public noncomputable section
namespace BGT.Root
open Walks Finset Real

variable {J : Type} [Fintype J] [Nonempty J] {η θ : ℝ} {n : ℕ}

/-- The uniform law on all elements of the finite nonempty index type. -/
def uniform (J : Type) [Fintype J] [Nonempty J] : Law J :=
  Law.uniform univ univ_nonempty

theorem uniform_avg (f : J → ℝ) :
    (uniform J).avg f = (Fintype.card J : ℝ)⁻¹ * ∑ x, f x := by
  simp only [uniform, Law.uniform, card_univ]

theorem iid_product (f : J → ℝ) (n : ℕ) :
    (uniform (Fin n → J)).avg (fun w => ∏ i, f (w i)) = ((uniform J).avg f) ^ n := by
  rw [uniform_avg, uniform_avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow, inv_pow]
  simpa only [prod_const, card_univ, Fintype.card_fin] using congrArg
    (fun z : ℝ => ((Fintype.card J : ℝ) ^ n)⁻¹ * z)
    (Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ x => f x)).symm

theorem sample_mgf (f : J → ℝ) (n : ℕ) (mean : (uniform J).avg f = 0)
    (bd : ∀ x, |f x| ≤ 1) (tp : 0 ≤ θ) (t1 : θ ≤ 1) :
    (uniform (Fin n → J)).avg (fun w => exp (θ*∑ i, f (w i))) ≤ exp ((n : ℝ) * θ ^ 2) := by
  have sm (x) (_ : x ∈ (uniform J).dom) : |θ * f x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg tp]
    exact (mul_le_of_le_one_right tp (bd x)).trans t1
  have sq : (uniform J).avg (fun x => f x ^ 2) ≤ 1 := by
    apply Law.le
    intro x _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
  have m := Law.exp_bound f tp sm mean.le sq
  simp only [mul_zero, zero_add, mul_one] at m
  simp only [mul_sum, exp_sum, exp_natCast_mul]
  rw [iid_product (fun x => exp (θ * f x))]
  exact pow_le_pow_left₀ ((uniform J).ge fun _ _ => (exp_pos _).le) m _

theorem sample_tail (f : J → ℝ) (n : ℕ) (mean : (uniform J).avg f = 0)
    (bd : ∀ x, |f x| ≤ 1) (ep : 0 < η) (e1 : η ≤ 1) :
    (uniform (Fin n → J)).avg
      (fun w => if (n : ℝ) * η < ∑ i, f (w i) then 1 else 0) ≤ exp (-n * η ^ 2 / 4) := by
  have t := sample_mgf f n mean bd (show 0 ≤ η / 2 by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ (exp_pos (η / 2 * (n * η)))
  rw [← exp_add, show η / 2 * (n * η) + -n * η ^ 2 / 4 = n * (η / 2) ^ 2 by ring, ← Law.mul]
  apply le_trans _ t
  apply Law.mono
  intro w _
  split
  · rename_i h
    rw [mul_one, exp_le_exp]
    exact mul_le_mul_of_nonneg_left h.le (by positivity)
  rw [mul_zero]
  exact (exp_pos _).le

/-- The sum of sampled values after subtracting their common mean. -/
def centered (f : J → ℝ) (w : Fin n → J) := ∑ i, (f (w i) - (uniform J).avg f)

theorem sample_two_sided (f : J → ℝ) (n : ℕ) (bd : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ep : 0 < η) (e1 : η ≤ 1) :
    (uniform (Fin n → J)).avg (fun w => if (n : ℝ) * η < |centered f w| then 1 else 0) ≤
      2 * exp (-n * η ^ 2 / 4) := by
  let c := (uniform J).avg f
  have lo : 0 ≤ c := Law.ge _ fun x _ => (bd x).1
  have hi : c ≤ 1 := Law.le _ fun x _ => (bd x).2
  have h (x) : |f x - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith [bd x]
  have p := sample_tail (fun x => f x - c) n (by rw [Law.sub, Law.const]; exact sub_self _)
    h ep e1
  have q := sample_tail (fun x => c - f x) n (by rw [Law.sub, Law.const]; exact sub_self _)
    (fun x => by rw [abs_sub_comm]; exact h x) ep e1
  rw [two_mul]
  refine le_trans ?_ (add_le_add p q)
  rw [← Law.add]
  apply Law.mono
  intro w _
  have e : ∑ i, (c - f (w i)) = -centered f w := by
    rw [centered, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    exact (neg_sub _ _).symm
  rw [e]
  change (if (n : ℝ) * η < |centered f w| then 1 else 0) ≤
    (if (n : ℝ) * η < centered f w then 1 else 0) + _
  simp only [lt_abs]
  split_ifs <;> norm_num
  grind

end BGT.Root
