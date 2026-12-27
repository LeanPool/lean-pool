/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ClassicalEllipticFunctions.Eisenstein
public import LeanPool.ClassicalEllipticFunctions.Heat
public import LeanPool.ClassicalEllipticFunctions.Sigma
public import LeanPool.ClassicalEllipticFunctions.SpecialLattices
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Complex Filter PeriodPair Polynomial LeanPool.ClassicalEllipticFunctions
open scoped Nat Real Topology

public theorem problem_deriv_deriv_derivWeierstrassP :
    ∀ (L : PeriodPair) {z : ℂ}, z ∉ L.lattice →
      deriv (deriv ℘'[L]) z = 12 * ℘[L] z * ℘'[L] z :=
  _root_.LeanPool.ClassicalEllipticFunctions.deriv_deriv_derivWeierstrassP

public theorem problem_exists_iteratedDeriv_weierstrassP :
    ∀ (L : PeriodPair) (n : ℕ),
      ∃ P : ℂ[X], P.natDegree = n + 1 ∧ (derivative P).natDegree = n ∧
        ∀ z ∉ L.lattice, iteratedDeriv (2 * n) ℘[L] z = P.eval (℘[L] z) ∧
          iteratedDeriv (2 * n + 1) ℘[L] z = ℘'[L] z * (derivative P).eval (℘[L] z) :=
  _root_.LeanPool.ClassicalEllipticFunctions.exists_iteratedDeriv_weierstrassP

public theorem problem_eqOn_weierstrassP_of_periodic :
    ∀ (L : PeriodPair) {f : ℂ → ℂ}, f.Periodic L.ω₁ → f.Periodic L.ω₂ →
      (∀ z ∉ L.lattice, DifferentiableAt ℂ f z) →
      Tendsto (fun z => f z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0) →
      Set.EqOn f ℘[L] (L.lattice : Set ℂ)ᶜ :=
  _root_.LeanPool.ClassicalEllipticFunctions.eqOn_weierstrassP_of_periodic

public theorem problem_G_recursion :
    ∀ (L : PeriodPair) (m : ℕ),
      ((m : ℂ) + 4) * ((m : ℂ) - 1) * ((m : ℂ) + 6) * L.G (m + 5) =
        6 * ∑ i ∈ Finset.range m,
          ((i : ℂ) + 2) * ((m : ℂ) + 1 - i) * L.G (i + 3) * L.G (m - i + 2) :=
  _root_.LeanPool.ClassicalEllipticFunctions.G_recursion

public theorem problem_G_mem_adjoin :
    ∀ (L : PeriodPair) {n : ℕ}, 3 ≤ n → L.G n ∈ Algebra.adjoin ℚ ({L.G 4, L.G 6} : Set ℂ) :=
  _root_.LeanPool.ClassicalEllipticFunctions.G_mem_adjoin

public theorem problem_hasSum_weierstrassZeta_sub_inv :
    ∀ (L : PeriodPair) {r : ℝ}, (∀ l ∈ L.lattice, l ≠ 0 → r ≤ ‖l‖) → ∀ {z : ℂ}, ‖z‖ < r →
      HasSum (fun k : ℕ => -(L.G (2 * k + 4) * z ^ (2 * k + 3)))
        (L.weierstrassZeta z - 1 / z) :=
  _root_.LeanPool.ClassicalEllipticFunctions.hasSum_weierstrassZeta_sub_inv

public theorem problem_iteratedDeriv_weierstrassZeta_sub_inv :
    ∀ (L : PeriodPair) {n : ℕ}, n ≠ 0 →
      iteratedDeriv (n + 1) (fun u => L.weierstrassZeta u - 1 / u) 0 =
        -((n + 1)! * L.G (n + 2)) :=
  _root_.LeanPool.ClassicalEllipticFunctions.iteratedDeriv_weierstrassZeta_sub_inv

public theorem problem_weierstrassZeta_add_int_mul_add :
    ∀ (L : PeriodPair) (m n : ℤ) {z : ℂ}, z ∉ L.lattice →
      L.weierstrassZeta (z + (m * L.ω₁ + n * L.ω₂)) =
        L.weierstrassZeta z + (m * L.eta₁ + n * L.eta₂) :=
  _root_.LeanPool.ClassicalEllipticFunctions.weierstrassZeta_add_int_mul_add

public theorem problem_weierstrassZeta_add_sub_eq_tsum :
    ∀ (L : PeriodPair) {ω : ℂ}, ω ∈ L.lattice → ω ≠ 0 → ∀ {z : ℂ}, z ∉ L.lattice →
      L.weierstrassZeta (z + ω) - L.weierstrassZeta z = 3 / ω - ω ^ 2 * ∑' l : L.lattice,
        if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω)) :=
  _root_.LeanPool.ClassicalEllipticFunctions.weierstrassZeta_add_sub_eq_tsum

public theorem problem_weierstrassSigma_add :
    ∀ (L : PeriodPair) {ω : ℂ}, ω ∈ L.lattice → ω / 2 ∉ L.lattice → ∀ (z : ℂ),
      L.weierstrassSigma (z + ω) =
        -exp (2 * L.weierstrassZeta (ω / 2) * (z + ω / 2)) * L.weierstrassSigma z :=
  _root_.LeanPool.ClassicalEllipticFunctions.weierstrassSigma_add

public theorem problem_jacobiTheta₁_transformation :
    ∀ (z : ℂ) {τ : ℂ}, 0 < τ.im →
      jacobiTheta₁ z τ =
        I * (I / τ) ^ (1 / 2 : ℂ) * exp (-(I * π * z ^ 2 / τ)) * jacobiTheta₁ (z / τ) (-1 / τ) :=
  _root_.LeanPool.ClassicalEllipticFunctions.jacobiTheta₁_transformation

public theorem problem_jacobi_identity_odd_squares :
    ∀ {T : ℂ}, 0 < T.re →
      ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π * T)) =
        1 / T ^ (3 / 2 : ℂ) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π / T)) :=
  _root_.LeanPool.ClassicalEllipticFunctions.jacobi_identity_odd_squares

public theorem problem_jacobiTheta₂_heat :
    ∀ (z : ℂ) {τ : ℂ}, 0 < τ.im →
      deriv (fun w => deriv (fun w => jacobiTheta₂ w τ) w) z =
        4 * π * I * deriv (fun s => jacobiTheta₂ z s) τ :=
  _root_.LeanPool.ClassicalEllipticFunctions.jacobiTheta₂_heat

public theorem problem_jacobiTheta₁_heat :
    ∀ (v : ℂ) {t : ℂ}, 0 < t.im →
      deriv (fun v => deriv (fun v => jacobiTheta₁ v t) v) v =
        4 * π * I * deriv (fun t => jacobiTheta₁ v t) t :=
  _root_.LeanPool.ClassicalEllipticFunctions.jacobiTheta₁_heat

public theorem problem_G_eq_zero_of_mul_lattice :
    ∀ (L : PeriodPair) {u : ℂ}, u ≠ 0 → (∀ x ∈ L.lattice, u * x ∈ L.lattice) →
      (∀ x ∈ L.lattice, u⁻¹ * x ∈ L.lattice) → ∀ {n : ℕ}, u ^ n ≠ 1 → L.G n = 0 :=
  _root_.LeanPool.ClassicalEllipticFunctions.G_eq_zero_of_mul_lattice

public theorem problem_squareLattice_g₃ : squareLattice.g₃ = 0 :=
  _root_.LeanPool.ClassicalEllipticFunctions.squareLattice_g₃

public theorem problem_hexLattice_g₂ : hexLattice.g₂ = 0 :=
  _root_.LeanPool.ClassicalEllipticFunctions.hexLattice_g₂
