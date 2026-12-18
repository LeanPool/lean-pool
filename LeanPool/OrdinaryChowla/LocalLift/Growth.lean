/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # Composing bounds on the logarithmic scale -/

@[expose] public section
noncomputable section
open OAI.Erdos3 Polynomial
namespace Chowla.LocalLift

/-- The cost is represented by a polynomial with natural coefficients. -/
def Cost (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ u : ℝ, f u = P.eval₂ (Nat.castRingHom ℝ) u

namespace Cost
variable {f g : ℝ → ℝ}

theorem var : Cost (fun u => u) :=
  ⟨X, fun _ => by simp⟩
theorem nat (a : ℕ) : Cost (fun _ => (a : ℝ)) :=
  ⟨C a, fun _ => by simp⟩
theorem one : Cost (fun _ => (1 : ℝ)) := by simpa using nat 1
theorem two : Cost (fun _ => (2 : ℝ)) := by simpa using nat 2
theorem three : Cost (fun _ => (3 : ℝ)) := by simpa using nat 3
theorem four : Cost (fun _ => (4 : ℝ)) := by simpa using nat 4
theorem fortyThree : Cost (fun _ => (43 : ℝ)) := by simpa using nat 43

theorem add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun u => by simp only [hP, hQ, eval₂_add]⟩

theorem mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun u => by simp only [hP, hQ, eval₂_mul]⟩

theorem pow (hf : Cost f) (a : ℕ) : Cost (fun u => (f u) ^ a) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ a, fun u => by simp only [hP, eval₂_pow]⟩

theorem bound (hf : Cost f) : ∃ C : ℕ, 2 ≤ C ∧ ∀ u, 0 ≤ u → f u ≤ (u + C) ^ C := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨C, hC, hc⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun u hu => ?_⟩
  rw [hP]
  exact hc u hu

end Cost
end Chowla.LocalLift
