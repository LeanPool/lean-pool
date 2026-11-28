/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.FourExponentials.ExistsIntNorm
public import LeanPool.FourExponentials.ExistsIteratedDerivReducedPresentation
public import LeanPool.FourExponentials.ExistsPowMulPowLeExpSqMulSqrtLog
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.FourExponentials.NormToPolynomialAlgColumn

/-!
# A small nonzero derivative gives an integer polynomial that is small at `ω`

Write `φ(P) = P(ω, ω₁)` for `P ∈ ℤ[X][Y]`, `d = deg Q`, `s = √(log N)`, `A = N² s`, `B = N² / s`
and `S = ⌊B⌋`. The auxiliary function is
`F_q(z) = ∑ (∑_{μ,ν} q_{ijkμν} ω^μ ω₁^ν) z^i e^((j x₁ + k x₂) z)`, with integers
`|q_{ijkμν}| ≤ e^(κ A)`, `i < S`, `j, k < 2N`, `μ < M ≤ κ S` and `ν < d`.

At the point `a y₁ + b y₂` and the order `m < S / 2`, `Λ F_q⁽ᵐ⁾(a y₁ + b y₂) = φ(Pol)` with
`Λ ≠ 0` and `Pol = ∑ q_{ijkμν} R_{ijkμν}` of `Y`-degree below `d`. Both `|Λ|` and the lengths of
the `R_{ijkμν}` are at most `e^(κ₅ A)`, so `Pol` has length at most `e^(β A)` and `X`-degree at
most `e = M + c (1 + m + S) ≤ (κ + 3 c) B`. If `F_q⁽ᵐ⁾(a y₁ + b y₂) ≠ 0`, the norm of `φ(Pol)`
down to `ℚ(ω)` is an integer polynomial `P ≠ 0` of length at most `(c₁ e^(β A))^d` and degree at
most `d (e + c₁)`, with `|P(ω)| ≤ |φ(Pol)| (c₁ e^(β A) max(1, |ω|)^e)^d`. One constant `k`
bounds the three exponents. So `|P(ω)| ≤ e^(k A - N⁴ s / κ')` when
`|F_q⁽ᵐ⁾(a y₁ + b y₂)| ≤ e^(-N⁴ s / κ')`, and this is below `e^(-C (k A) (k B)) = e^(-C k² N⁴)`
as soon as `s ≥ 2 κ' (|C| k² + k + 1)`.

The proof is `norm_to_polynomial_alg_column`, applied through `ReducedPresentations.mono` to the
presentation of `exists_iteratedDeriv_reduced_presentation`, whose `X`-degrees are at most
`M + c (1 + m + S)`. That case only gives the weaker bound `e ≤ (κ + 31 c) B`, which is enough.

From `Diaz/Mirror/norm_to_polynomial_alg.lean` of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) at `465147a`, where it mirrors the
proof accepted on Prove2Me as `FourExp.norm_to_polynomial_alg`.
-/

@[expose] public section

namespace FourExponentials

open Polynomial NormToPolynomialAlg

/-- **From a small value to a small polynomial.** Let $x_1,x_2,y_1,y_2\in\mathbb{C}$ have
presentation data, suppose every $e^{x_iy_j}$ is algebraic, and let $\kappa,\kappa'>0$. There is
$k>0$ such that for every $C$ there is $N_0$ with the following property. Let $N>N_0$, $M\le\kappa
S$, and let $q(i,j,h,\mu,\nu)$ be integers of absolute value at most $e^{\kappa N^{2}\sqrt{\log
N}}$. If $a<R_1$, $b<R_2$, $s<S'$ and
$$ 0<|F_q^{(s)}(ay_1+by_2)|\le\exp\bigl(-N^{4}\sqrt{\log N}/\kappa'\bigr), $$
then some $P\in\mathbb{Z}[X]$ is small at $\omega$ for $(N,C)$ with respect to the growth functions
of constant $k$. -/
theorem norm_to_polynomial_alg
    (x₁ x₂ y₁ y₂ : ℂ)
    (hexp : ∀ i j : Fin 2, IsAlgebraic ℚ (Complex.exp (![x₁, x₂] i * ![y₁,
        y₂] j))) (ω ω₁ : ℂ) (Q : Polynomial (Polynomial ℤ)) (hQm : Q.Monic)
    (hQroot : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ Q = 0)
    (hQmin : ∀ A : Polynomial (Polynomial ℤ), A.natDegree < Q.natDegree →
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ A = 0 → A = 0)
    (D : Polynomial (Polynomial ℤ)) (E G : Fin 2 → Polynomial (Polynomial ℤ)) (H : Fin 2 → Fin 2 →
        Polynomial (Polynomial ℤ))
    (hD : Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D ≠ 0) (hE : ∀ i,
        ![x₁, x₂] i * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
            Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (E i))
    (hG : ∀ j, ![y₁, y₂] j * Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (G j))
    (hH : ∀ i j, Complex.exp (![x₁, x₂] i * ![y₁, y₂] j) *
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ D =
            Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) ω) ω₁ (H i j))
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') :
    ∃ k : ℝ, 0 < k ∧ ∀ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N →
      ∀ M : ℕ, (M : ℝ) ≤ κ * ⌊(N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))⌋₊ →
      ∀ q : Fin ⌊(N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))⌋₊ → Fin (2 * N) → Fin (2 * N) → Fin M →
          Fin Q.natDegree → ℤ,
      (∀ i j k' μ ν, |((q i j k' μ ν : ℤ) : ℝ)| ≤ Real.exp (κ * ((N : ℝ) ^ 2 *
          Real.sqrt (Real.log (N : ℝ))))) →
      ∀ a b s : ℕ, a < 14 * ⌊(N : ℝ) / Real.sqrt (Real.log (N : ℝ))⌋₊ → b < 14 * ⌊(N : ℝ) *
          Real.sqrt (Real.log (N : ℝ))⌋₊ → s < ⌊(N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))⌋₊ / 2 →
      iteratedDeriv s (fun z : ℂ => ∑ i : Fin ⌊(N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))⌋₊,
          ∑ j : Fin (2 * N), ∑ k' : Fin (2 * N),
              (fun i j k' => ∑ μ : Fin M, ∑ ν : Fin Q.natDegree, ((q i j k' μ ν : ℤ) : ℂ) *
                  ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ)) i j k' * z ^ (i : ℕ) * Complex.exp ((((j : ℕ) : ℂ) *
                      x₁ + ((k' : ℕ) : ℂ) * x₂) * z)) ((a : ℂ) * y₁ + (b : ℂ) * y₂) ≠ 0 →
      ‖iteratedDeriv s (fun z : ℂ => ∑ i : Fin ⌊(N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))⌋₊,
          ∑ j : Fin (2 * N), ∑ k' : Fin (2 * N),
              (fun i j k' => ∑ μ : Fin M, ∑ ν : Fin Q.natDegree, ((q i j k' μ ν : ℤ) : ℂ) *
                  ω ^ (μ : ℕ) * ω₁ ^ (ν : ℕ)) i j k' * z ^ (i : ℕ) * Complex.exp ((((j : ℕ) : ℂ) *
                      x₁ + ((k' : ℕ) : ℂ) * x₂) * z)) ((a : ℂ) * y₁ + (b : ℂ) * y₂)‖
          ≤ Real.exp (-(((N : ℝ) ^ 4 * Real.sqrt (Real.log (N : ℝ))) / κ')) →
      ∃ P : Polynomial ℤ, P ≠ 0 ∧
        (∀ i : ℕ, |(P.coeff i : ℝ)| ≤ Real.exp (k * (if (N : ℝ) ≤ 3 then (N : ℝ) - 3 + 9 *
            Real.sqrt (Real.log 3) else (N : ℝ) ^ 2 * Real.sqrt (Real.log (N : ℝ))))) ∧
        (P.natDegree : ℝ) ≤ k * (if (N : ℝ) ≤ 3 then (N : ℝ) - 3 + 9 /
            Real.sqrt (Real.log 3) else (N : ℝ) ^ 2 / Real.sqrt (Real.log (N : ℝ))) ∧
        ‖Polynomial.aeval ω P‖ < Real.exp (-(C * (k * (if (N : ℝ) ≤ 3 then (N : ℝ) - 3 + 9 *
            Real.sqrt (Real.log 3) else (N : ℝ) ^ 2 * Real.sqrt (Real.log (N : ℝ)))) * (k *
                (if (N : ℝ) ≤ 3 then (N : ℝ) - 3 + 9 / Real.sqrt (Real.log 3) else (N : ℝ) ^ 2 /
                    Real.sqrt (Real.log (N : ℝ)))))) :=
  norm_to_polynomial_alg_column x₁ x₂ y₁ y₂ ω ω₁ Q hQm hQroot hQmin
    (ReducedPresentations.mono (deg := fun S _ _ m => 1 + m + S)
      (fun S T a m => Nat.le_add_right (1 + m + S) (T * a))
      (exists_iteratedDeriv_reduced_presentation x₁ x₂ y₁ y₂ hexp ω ω₁ Q hQm hQroot D E G H hD hE hG
        hH))
    κ κ' hκ hκ'

end FourExponentials
