/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.FourExponentials.ExistsIteratedDerivPresentationColumn
public import LeanPool.FourExponentials.ExistsModByMonicLengthLe
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import LeanPool.FourExponentials.ExistsIteratedDerivReducedPresentation

/-!
# The derivatives with integer unknowns, reduced modulo `Q`, in the column case

As in `exists_iteratedDeriv_reduced_presentation`, with
`exists_iteratedDeriv_presentation_column` in place of
`exists_iteratedDeriv_presentation`. Write `φ(P) = P(ω, ω₁)` and take
`R_{ijkμν} = (X^μ Y^ν P_{ijk}) mod Q`, where `P_{ijk}` and `Λ` present the derivatives with
coefficients `f_{ijk} = ∑ q_{ijkμν} ω^μ ω₁^ν`. Since `φ(Q) = 0`,
`φ(R_{ijkμν}) = ω^μ ω₁^ν φ(P_{ijk})`, which gives the identity after summing against `q_{ijkμν}`.

The only change is in the degrees. With `Z = 1 + m + S` and `Z' = 1 + m + S + T a`, the
`P_{ijk}` have length at most `c₄^(c₄ X') Y'^(c₄ Z)` and degrees at most `c₄ Z'` in `X` and in `Y`.
So `X^μ Y^ν P_{ijk}` has `Y`-degree at most `ν + c₄ Z'` with `ν < deg Q`, and the reduction
modulo `Q` multiplies the length by at most `C₀^(deg Q + c₄ Z')` and adds at most
`C₀ (ν + c₄ Z')` to the `X`-degrees. Both are absorbed into one constant `c`, using
`Z ≤ Z' ≤ X' = 1 + m + S + T (a + b)`: the length factor `Y'^(c Z)` keeps its exponent, and the
`X`-degrees are at most `M + c Z'`.

From `Diaz/Mirror/exists_iteratedDeriv_reduced_presentation_column.lean` of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) at `465147a`, where it mirrors the
proof accepted on Prove2Me as `FourExp.exists_iteratedDeriv_reduced_presentation_column`.
-/

@[expose] public section

namespace FourExponentials

/-- **Reduced presentations, one algebraic column.** In the setting of
`FourExponentials.exists_iteratedDeriv_presentation_column`, let moreover
$Q\in\mathbb{Z}[X][Y]$ be monic in $Y$ with $\varphi(Q)=0$. Then the conclusion of
`FourExponentials.exists_iteratedDeriv_reduced_presentation` holds with
the $X$-degree bound $M+c(1+m+S+Ta)$ in place of $M+c(1+m+S)$. -/
theorem exists_iteratedDeriv_reduced_presentation_column
    (x₁ x₂ y₁ y₂ : ℂ)
    (hexp₂ : ∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (![x₁, x₂] i * y₂)))
    (ω ω₁ : ℂ) (Q : Polynomial (Polynomial ℤ)) (hQm : Q.Monic)
    (hQroot : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ Q = 0)
    (D : Polynomial (Polynomial ℤ)) (E G : Fin 2 → Polynomial (Polynomial ℤ))
    (H : Fin 2 → Fin 2 → Polynomial (Polynomial ℤ))
    (hD : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D ≠ 0)
    (hE : ∀ i, ![x₁, x₂] i * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (E i))
    (hG : ∀ j, ![y₁, y₂] j * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (G j))
    (hH : ∀ i j, Complex.exp (![x₁, x₂] i * ![y₁, y₂] j) *
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (H i j)) :
    ∃ c : ℕ, ∀ S T M a b m : ℕ, ∃ Λ : ℂ, Λ ≠ 0 ∧
      ‖Λ‖ ≤ (c : ℝ) ^ (c * (1 + m + S + T * (a + b))) ∧
      ∃ R : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → Polynomial (Polynomial ℤ),
        (∀ i j k μ ν, (R i j k μ ν).natDegree < Q.natDegree) ∧
        (∀ i j k μ ν, ∑ r ∈ (R i j k μ ν).support, ∑ h ∈ ((R i j k μ ν).coeff r).support,
            (((R i j k μ ν).coeff r).coeff h).natAbs ≤
          c ^ (c * (1 + m + S + T * (a + b))) * (1 + m + S + T + a + b) ^ (c * (1 + m + S))) ∧
        (∀ i j k μ ν r, ((R i j k μ ν).coeff r).natDegree ≤ M + c * (1 + m + S + T * a)) ∧
        ∀ q : Fin S → Fin T → Fin T → Fin M → Fin Q.natDegree → ℤ,
          Λ * iteratedDeriv m (fun z : ℂ => ∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T,
              (∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
                ((q i j k μ ν : ℤ) : ℂ) * ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ)) * z ^ (i : ℕ) *
                Complex.exp ((((j : ℕ) : ℂ) * x₁ + ((k : ℕ) : ℂ) * x₂) * z))
            ((a : ℂ) * y₁ + (b : ℂ) * y₂) =
          Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁
            (∑ i : Fin S, ∑ j : Fin T, ∑ k : Fin T, ∑ μ : Fin M, ∑ ν : Fin Q.natDegree,
              Polynomial.C (Polynomial.C (q i j k μ ν)) * R i j k μ ν) :=
  reduce_presentation x₁ x₂ y₁ y₂ ω ω₁ Q hQm hQroot (fun S T a m => 1 + m + S + T * a)
    (fun S T a m => show 1 ≤ 1 + m + S + T * a by omega)
    (fun S T a b m => show 1 + m + S + T * a ≤ 1 + m + S + T * (a + b) by
      have := Nat.mul_le_mul_left T (Nat.le_add_right a b); omega)
    (exists_iteratedDeriv_presentation_column x₁ x₂ y₁ y₂ hexp₂ ω ω₁ D E G H hD hE hG hH)

end FourExponentials
