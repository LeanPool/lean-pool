/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BakerLinearForms.BakerLinearFormsInLogarithms
public import LeanPool.BakerLinearForms.BakerNumberFieldBasis
public import LeanPool.BakerLinearForms.SchneiderLangCartesian
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_baker_linear_forms_in_logarithms_theorem :
    ∀ (n : ℕ) (l : Fin n → ℂ),
      LinearIndependent ℚ l →
        (∀ (i : Fin n), IsAlgebraic ℚ (Complex.exp (l i))) →
          ∀ (b₀ : ℂ) (b : Fin n → ℂ),
            IsAlgebraic ℚ b₀ →
              (∀ (i : Fin n), IsAlgebraic ℚ (b i)) →
                (b₀ ≠ 0 ∨ ∃ (i : Fin n), b i ≠ 0) → b₀ + ∑ i : Fin n, b i * l i ≠ 0 :=
  _root_.BakerLinearForms.baker_linear_forms_in_logarithms_theorem

public theorem problem_baker_number_field_basis.{u_1} :
    ∀ (K : IntermediateField ℚ ℂ) {ι : Type u_1} [Fintype ι]
      (β : Module.Basis ι ℚ ↥K) (ℓ : ι → ℂ),
      (∀ (k : ι), IsAlgebraic ℚ (Complex.exp (ℓ k))) →
        IsAlgebraic ℚ (A := ℂ) (∑ k : ι, (↑((β : ι → ↥K) k) : ℂ) * ℓ k) → ∀ (k : ι), ℓ k = 0 :=
  _root_.BakerLinearForms.Transcendence.baker_number_field_basis

public theorem problem_schneider_lang_cartesian.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] {d₁ : ℕ} (x : Fin d₁ → ι → ℂ),
      (∀ (i : Fin d₁) (ν : ι), IsAlgebraic ℚ (x i ν)) →
        LinearIndependent ℚ x →
          ∀ (y : ι → ι → ℂ),
            LinearIndependent ℂ y →
              ∀ (ι₀ : Option ι),
                Fintype.card ι < (ι₀.elim 0 fun (_x : ι) ↦ 1) + d₁ →
                  (∀ (k : ι), ι₀ = Option.some k → ∀ (j : ι), IsAlgebraic ℚ (y j k)) →
                    (∀ (i : Fin d₁) (j : ι),
                        IsAlgebraic ℚ (Complex.exp (∑ ν : ι, x i ν * y j ν))) →
                      False :=
  _root_.BakerLinearForms.Transcendence.schneider_lang_cartesian
