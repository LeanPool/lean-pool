/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily.VariationQuotient

/-! # Regularity of the frozen source phase

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 310–325.
The stored short base is used literally. No equality of endpoint derivatives with the
zero-parameter evaluator is needed for this regularity assertion.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- The explicit modified exponential template composed with the family quotient is C¹
on an open neighborhood of its closed tube. Source: §3.2, lines 310–325. Every finite
sum, product and exponential in the phase is analytic; constant division is scalar
multiplication, even if theta is zero. Take the open analytic locus of the composition.
No root, coefficient sign, interval nondegeneracy or transport estimate is needed. -/
theorem frozen_template_phase_regular {n bBudget M N : ℕ} (A : AnalyticFamily n bBudget M)
    (a γ : ℝ) (α b : Fin N → ℝ) (ell : ℕ) (theta : ℚ) (T : ℝ) :
    let ψ := fun u : ℝ ↦
      γ + (∑ i : Fin N, α i * Real.exp (-b i * Real.exp (-(ell : ℝ)) * Real.exp u)) -
      Real.exp (2 * a * (ell : ℝ) - 2 * a * (Real.exp ((theta : ℝ) * u) - 1) /
        (theta : ℝ)) *
        (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp (ell : ℝ) * Real.exp (-u)))
    let f := fun x ↦ ψ (T * (A.forward.firstVariation x / A.base.eval x))
    ∃ V : Set ℝ, IsOpen V ∧ Icc A.lower A.upper ⊆ V ∧ ContDiffOn ℝ 1 f V := by
  dsimp only
  let ψ := fun u : ℝ ↦
    γ + (∑ i : Fin N, α i * Real.exp (-b i * Real.exp (-(ell : ℝ)) * Real.exp u)) -
    Real.exp (2 * a * (ell : ℝ) - 2 * a * (Real.exp ((theta : ℝ) * u) - 1) /
      (theta : ℝ)) *
      (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp (ell : ℝ) * Real.exp (-u)))
  have hψ (u : ℝ) : AnalyticAt ℝ ψ u := by
    dsimp [ψ]
    simp only [div_eq_mul_inv]
    fun_prop
  let f := fun x ↦ ψ (T * (A.forward.firstVariation x / A.base.eval x))
  refine ⟨{x | AnalyticAt ℝ f x}, isOpen_analyticAt ℝ f, ?_, ?_⟩
  · intro x hx
    exact (hψ _).comp (analyticAt_const.mul (analytic_family_variation_quotient A x hx))
  · exact (show AnalyticOnNhd ℝ f {x | AnalyticAt ℝ f x} from fun _ h ↦
    h).contDiffOn_of_completeSpace

end Hilbert16
