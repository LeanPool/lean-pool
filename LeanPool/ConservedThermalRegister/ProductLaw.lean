/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeSpectrum

/-! # Exact physical characteristic product on the native register
The finite law below is the pushforward of independent, integer-valued site inputs by U3.Q.
Its finite alphabet may be the entire residue space modulo 2^n, so the construction does
not impose bounded raw inputs or a truncation when fed the periodized single-site law. -/

@[expose] public section

namespace C200.Entropy.Pulse
variable {A : Type*} [Fintype A]

/-- Exact probability mass of the charge obtained from independent integer-valued digits. -/
noncomputable def iidCharge (n : ℕ) (s : A → ℤ) (q : A → ℝ) (g : U3.G n) : ℝ :=
  ∑ x : Fin n → A, if U3.Q (fun i => s (x i)) = g then ∏ i, q (x i) else 0

/-- Nonnegativity of the register pushforward. -/
theorem iidCharge_nonneg {n : ℕ} (s : A → ℤ) {q : A → ℝ} (h : ∀ a, 0 ≤ q a) (g : U3.G n) :
    0 ≤ iidCharge n s q g := by
  apply Finset.sum_nonneg; intro x _; split
  · apply Finset.prod_nonneg; intro i _; exact h _
  · rfl

/-- Normalization of the native integer register pushforward; summing over empty sites works too. -/
theorem iidCharge_one (n : ℕ) (s : A → ℤ) {q : A → ℝ} (h : ∑ a, q a = 1) :
    ∑ g, iidCharge n s q g = 1 := by
  classical
  simp only [iidCharge, Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin n → A))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Fintype.prod_sum]; simp [h]

/-- Exact one-site Fourier mean, with phase in turns and the actual integer digit s(a). -/
noncomputable def siteMean (s : A → ℤ) (q : A → ℝ) (t : ℝ) : ℂ :=
  ∑ a, (q a : ℂ) * circlePhase (t * (s a : ℝ))

/-- The expectation of a genuine forced character on the true finite register is the
product of one-site characteristic functions; no independent canonical-bit assumption. -/
theorem iid_character_product (n : ℕ) (s : A → ℤ) (q : A → ℝ) (f : ℕ → ℤ) :
    (∑ g : U3.G n, (iidCharge n s q g : ℂ) * groupChar f g) =
      ∏ i : Fin n, siteMean s q (phase f (i.val + 1)) := by
  classical
  unfold iidCharge siteMean
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro x _
  have e (g : U3.G n) :
      ((if U3.Q (fun i => s (x i)) = g then (∏ i, q (x i)) else 0 : ℝ) : ℂ) * groupChar f g =
       if U3.Q (fun i => s (x i)) = g then (∏ i, (q (x i) : ℂ)) * groupChar f (U3.Q (fun i => s (x
         i))) else 0 := by
    split <;> simp_all
  simp_rw [e]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, groupChar_Q, rawChar, circle_sum,
    Finset.prod_mul_distrib]
end C200.Entropy.Pulse
