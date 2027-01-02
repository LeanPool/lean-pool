/-
Copyright (c) 2027 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GaussCyclotomy.Polygon
public import LeanPool.GaussCyclotomy.Resolvents
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Finset Polynomial GaussCyclotomy MohrMascheroni

public theorem problem_regular_polygon_iff :
    ∀ {N : ℕ}, N ≠ 0 →
      ((∀ z : ℂ, z ^ N = 1 → RulerCompassConstructible {0, 1} z) ↔
        ∃ (a : ℕ) (s : Finset ℕ),
          (∀ p ∈ s, p.Prime ∧ ∃ v : ℕ, p = 2 ^ 2 ^ v + 1) ∧ N = 2 ^ a * ∏ p ∈ s, p) :=
  GaussCyclotomy.regular_polygon_iff

public theorem problem_rulerCompassConstructible_iff :
    ∀ {z : ℂ}, RulerCompassConstructible {0, 1} z ↔ Quad z :=
  GaussCyclotomy.rulerCompassConstructible_iff

public theorem problem_constructible_iff :
    ∀ {N : ℕ}, N ≠ 0 →
      (GaussCyclotomy.Constructible (Real.cos (2 * Real.pi / N)) ↔ ∃ k : ℕ, N.totient = 2 ^ k) :=
  GaussCyclotomy.constructible_iff

public theorem problem_cos_17 :
    Real.cos (2 * Real.pi / 17) =
      -1 / 16 + 1 / 16 * √17 + 1 / 16 * √(34 - 2 * √17) +
        1 / 8 * √(17 + 3 * √17 - √(34 - 2 * √17) - 2 * √(34 + 2 * √17)) :=
  GaussCyclotomy.cos_17

public theorem problem_per_polynomial :
    ∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} [Fact n.Prime] [IsCyclotomicExtension {n} ℚ K]
      {r : K} (hr : IsPrimitiveRoot r n) {f : ℕ} {h : ZMod n}, IsPrimitiveRoot h f → f ≠ 0 →
      ∀ {a : ZMod n}, a ≠ 0 → ∀ b : ZMod n,
        ∃ P : ℚ[X], per (br hr) h f b = aeval (per (br hr) h f a) P :=
  GaussCyclotomy.per_polynomial

public theorem problem_symmetric_periods :
    ∀ {K : Type*} [Field K] {n : ℕ} [Fact n.Prime] (ψ : AddChar (ZMod n) K) {g : ZMod n},
      IsPrimitiveRoot g (n - 1) → ∀ {e b c : ℕ}, n - 1 = e * (b * c) →
      ∀ (a : ZMod n) (F : MvPolynomial (Fin b) ℤ), F.IsSymmetric →
        ∃ (A : ℤ) (B : ℕ → ℤ), ∀ l : ZMod n,
          MvPolynomial.aeval
            (fun j : Fin b ↦ per ψ ((g ^ e) ^ b) c (l * (a * (g ^ e) ^ (j : ℕ)))) F =
          A + ∑ i ∈ range e, B i * per ψ (g ^ e) (b * c) (l * g ^ i) :=
  GaussCyclotomy.symmetric_periods

public theorem problem_two_periods :
    ∀ {K : Type*} [Field K] {n : ℕ} [Fact n.Prime] {r : K} {g : ZMod n} {m : ℕ} [CharZero K]
      (hr : IsPrimitiveRoot r n), IsPrimitiveRoot g (n - 1) → n - 1 = 2 * m →
      ∀ {a : ZMod n}, a ≠ 0 →
        per (br hr) (g ^ 2) m a + per (br hr) (g ^ 2) m (a * g) = -1 ∧
        (per (br hr) (g ^ 2) m a - per (br hr) (g ^ 2) m (a * g)) ^ 2 =
          if n % 4 = 1 then (n : K) else -n :=
  GaussCyclotomy.two_periods

public theorem problem_four_X :
    ∀ {n : ℕ} [Fact n.Prime], n ≠ 2 →
      ∃ Y Z : ℤ[X],
        4 * ∑ i ∈ range n, (X : ℤ[X]) ^ i =
          Y ^ 2 - (if n % 4 = 1 then (n : ℤ[X]) else -n) * Z ^ 2 ∧
        Y.natDegree = (n - 1) / 2 ∧ Y.coeff ((n - 1) / 2) = 2 ∧ Y.coeff ((n - 1) / 2 - 1) = 1 ∧
        Z.natDegree = (n - 1) / 2 - 1 ∧ Z.coeff ((n - 1) / 2 - 1) = 1 :=
  GaussCyclotomy.four_X

public theorem problem_cubic :
    ∀ {K : Type*} [Field K] {n : ℕ} [Fact n.Prime] {r : K} {g : ZMod n} {m : ℕ} [CharZero K]
      (hr : IsPrimitiveRoot r n), IsPrimitiveRoot g (n - 1) → n - 1 = 3 * m → m ≠ 0 →
      ∀ {k N : ℤ}, 4 * (n : ℤ) = (3 * k - 2) ^ 2 + 27 * N ^ 2 →
        ∃ C : ℤ, 9 * C = m + k * n ∧
          (X - Polynomial.C (per (br hr) (g ^ 3) m 1)) *
            (X - Polynomial.C (per (br hr) (g ^ 3) m g)) *
            (X - Polynomial.C (per (br hr) (g ^ 3) m (g ^ 2))) =
            X ^ 3 + X ^ 2 - Polynomial.C (m : K) * X - Polynomial.C (C : K) :=
  GaussCyclotomy.cubic

public theorem problem_resolvent_power :
    ∀ {K : Type*} [Field K] {n : ℕ} [Fact n.Prime] (ψ : AddChar (ZMod n) K) {g : ZMod n},
      IsPrimitiveRoot g (n - 1) → ∀ {α β γ : ℕ}, n - 1 = α * (β * γ) →
      ∀ {R : K}, R ^ β = 1 → ∀ {k : ℕ}, k ≤ β →
        ∃ (N : Algebra.adjoin ℤ {R}) (A : ℕ → Algebra.adjoin ℤ {R}),
          res ψ g α β γ R 1 ^ (β - k) * res ψ g α β γ R k =
            N + ∑ i ∈ range α, (A i : K) * per ψ (g ^ α) (β * γ) (g ^ i) :=
  GaussCyclotomy.resolvent_power

public theorem problem_resolvent_ne_zero :
    ∀ {K : Type*} [Field K] {n : ℕ} [Fact n.Prime] [CharZero K] {r : K}
      (hr : IsPrimitiveRoot r n) {g : ZMod n}, IsPrimitiveRoot g (n - 1) →
      ∀ {α β γ : ℕ}, n - 1 = α * (β * γ) → ∀ {R : K}, IsPrimitiveRoot R β →
        ∀ k : ℕ, res (br hr) g α β γ R k ≠ 0 :=
  GaussCyclotomy.resolvent_ne_zero
