/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.Cast

/-!
# Tensor Bernstein polynomials on a box

The box is `[a, a + L]`, with the normalized coordinate `(x - a)/L` (`SoS.MIS.aff`), in any
commutative `ℝ`-algebra. For grid values `c k l` at the points `xₖ = a + k L / N`
(`SoS.MIS.grid`), the tensor Bernstein polynomial is
`P(x, y) = ∑_{k ≤ N} ∑_{l ≤ M} c k l B_{N,k}(x) B_{M,l}(y)` (`SoS.MIS.tensor`), with
`B_{N,k}(x) = C(N, k) t^k (1 - t)^{N-k}` at `t = (x - a)/L` (`SoS.MIS.bern`).

* Partition of unity and reproduction of linear functions: `SoS.MIS.sum_bern`,
  `SoS.MIS.sum_grid_mul_bern`, `SoS.MIS.tensor_grid_mul_grid`.
* Derivatives in the normalized coordinates are finite differences
  (`SoS.MIS.tensorD_eq`): `∑ c_k B_{N,k}^{(j)} = N (N - 1) ⋯ (N - j + 1) ∑ (Δʲ c)_k B_{N-j,k}`.
* The second derivatives, raised to degree `(N, N)`, have the coefficients `SoS.MIS.hessXX`,
  `SoS.MIS.hessXY`, `SoS.MIS.hessYY` (`SoS.MIS.tensorD_two_zero` and its companions), averages
  of second differences with weights summing to `1` (`SoS.MIS.le_hessXX` and the like).
* On the box, `B_{N,k} ≥ 0`, so `P ≥ 0` for nonnegative grid values (`SoS.MIS.bern_nonneg`,
  `SoS.MIS.tensor_nonneg`), and Jensen's inequality: for `J` concave in each variable, `P ≤ J` at
  the grid values of `J` (`SoS.MIS.tensor_le_of_concaveOn`).
* Sum-of-squares proofs: from proofs of `x - a ≥ 0` and `a + L - x ≥ 0` of degree `d` with at
  most `q₀` hypotheses in each term of the proof and sizes `s₁`, `s₂`, the basis polynomial
  `B_{N,k}(x) ≥ 0`
  in degree `N d`, with at most `2 q₀` constraints, and size `C(N, k) (s₁/L)^k (s₂/L)^{N-k}`
  (`SoS.Derives.bern`), and, with such proofs for `y` of sizes `s₃`, `s₄`, a tensor polynomial with
  grid values in `[0, B]` in degree `(N + M) d`, with at most `4 q₀` constraints, and size
  `B ((s₁ + s₂)/L)^N ((s₃ + s₄)/L)^M` (`SoS.Derives.tensor_of_nonneg`).
-/

@[expose] public section

namespace SoS

namespace MIS

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-! ### Definitions -/

/-- The normalized coordinate `(x - a)/L` of the box `[a, a + L]`, in an `ℝ`-algebra. -/
noncomputable def aff (a L : ℝ) (x : R) : R := algebraMap ℝ R L⁻¹ * (x - algebraMap ℝ R a)

/-- The Bernstein basis polynomial `B_{N,k}(x) = C(N, k) t^k (1 - t)^{N-k}`, `t = (x - a)/L`. -/
noncomputable def bern (N k : ℕ) (a L : ℝ) (x : R) : R :=
  Polynomial.aeval (aff a L x) (bernsteinPolynomial ℝ N k)

/-- The `j`-th derivative of the Bernstein basis polynomial in the normalized coordinate,
evaluated at `t = (x - a)/L`. -/
noncomputable def bernD (j N k : ℕ) (a L : ℝ) (x : R) : R :=
  Polynomial.aeval (aff a L x) (Polynomial.derivative^[j] (bernsteinPolynomial ℝ N k))

/-- The tensor Bernstein polynomial `∑_{k ≤ N} ∑_{l ≤ M} c k l B_{N,k}(x) B_{M,l}(y)`. -/
noncomputable def tensor (N M : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) : R :=
  ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    algebraMap ℝ R (c k l) * (bern N k a L x * bern M l a L y)

/-- The derivative `∂ᵢ_t ∂ʲ_u` of the tensor Bernstein polynomial of degree `(N, N)` in the
normalized coordinates `t`, `u`. -/
noncomputable def tensorD (i j N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) : R :=
  ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
    algebraMap ℝ R (c k l) * (bernD i N k a L x * bernD j N l a L y)

/-- The forward difference `c (k + 1) l - c k l` in the first index. -/
def fdx (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun k l ↦ c (k + 1) l - c k l

/-- The forward difference `c k (l + 1) - c k l` in the second index. -/
def fdy (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun k l ↦ c k (l + 1) - c k l

/-- The grid point `xₖ = a + k L / N` of the box `[a, a + L]`. -/
noncomputable def grid (a L : ℝ) (N k : ℕ) : ℝ := a + k * L / N

/-- Minus the coefficients of `∂²P/∂x²` in the basis `B_{N,k}(x) B_{N,l}(y)`: averages of second
differences in the first index. -/
noncomputable def hessXX (N : ℕ) (c : ℕ → ℕ → ℝ) (L : ℝ) (k l : ℕ) : ℝ :=
  -((N : ℝ) * (N - 1) / L ^ 2) * ∑ e ∈ (range 3).filter (· ≤ k),
    ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * (fdx^[2] c) (k - e) l

/-- Minus the coefficients of `∂²P/∂y²` in the basis `B_{N,k}(x) B_{N,l}(y)`. -/
noncomputable def hessYY (N : ℕ) (c : ℕ → ℕ → ℝ) (L : ℝ) (k l : ℕ) : ℝ :=
  -((N : ℝ) * (N - 1) / L ^ 2) * ∑ e ∈ (range 3).filter (· ≤ l),
    ((N - 2).choose (l - e) * (2 : ℕ).choose e / N.choose l : ℝ) * (fdy^[2] c) k (l - e)

/-- The coefficients of `∂²P/∂x∂y` in the basis `B_{N,k}(x) B_{N,l}(y)`. -/
noncomputable def hessXY (N : ℕ) (c : ℕ → ℕ → ℝ) (L : ℝ) (k l : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 / L ^ 2) * ∑ e ∈ (range 2).filter (· ≤ k), ∑ d ∈ (range 2).filter (· ≤ l),
    ((N - 1).choose (k - e) / N.choose k * ((N - 1).choose (l - d) / N.choose l) : ℝ) *
      fdx (fdy c) (k - e) (l - d)

/-! ### Algebra homomorphisms -/

theorem map_aff {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (a L : ℝ) (x : R) :
    φ (aff a L x) = aff a L (φ x) := by
  simp only [aff, map_mul, map_sub, AlgHom.commutes]

theorem map_bern {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (N k : ℕ) (a L : ℝ)
    (x : R) : φ (bern N k a L x) = bern N k a L (φ x) := by
  rw [bern, bern, ← map_aff φ, Polynomial.aeval_algHom_apply]

private theorem map_bernD {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (j N k : ℕ)
    (a L : ℝ) (x : R) : φ (bernD j N k a L x) = bernD j N k a L (φ x) := by
  rw [bernD, bernD, ← map_aff φ, Polynomial.aeval_algHom_apply]

theorem map_tensor {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (N M : ℕ)
    (c : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    φ (tensor N M c a L x y) = tensor N M c a L (φ x) (φ y) := by
  simp only [tensor, map_sum, map_mul, AlgHom.commutes, map_bern]

theorem map_tensorD {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (i j N : ℕ)
    (c : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    φ (tensorD i j N c a L x y) = tensorD i j N c a L (φ x) (φ y) := by
  simp only [tensorD, map_sum, map_mul, AlgHom.commutes, map_bernD]

/-! ### Linearity, partition of unity, reproduction -/

theorem tensor_sub (N M : ℕ) (c c' : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    tensor N M c a L x y - tensor N M c' a L x y = tensor N M (c - c') a L x y := by
  simp only [tensor, ← sum_sub_distrib, Pi.sub_apply, map_sub, sub_mul]

theorem bern_eq (N k : ℕ) (a L : ℝ) (x : R) :
    bern N k a L x = (N.choose k : R) * aff a L x ^ k * (1 - aff a L x) ^ (N - k) := by
  simp [bern, bernsteinPolynomial]

theorem sum_bern (N : ℕ) (a L : ℝ) (x : R) : ∑ k ∈ range (N + 1), bern N k a L x = 1 := by
  simpa only [bern, map_sum, map_one] using
    congrArg (Polynomial.aeval (aff a L x)) (bernsteinPolynomial.sum ℝ N)

private theorem sum_natCast_mul_bern (N : ℕ) (a L : ℝ) (x : R) :
    ∑ k ∈ range (N + 1), (k : R) * bern N k a L x = N * aff a L x := by
  simpa [bern, map_sum, nsmul_eq_mul] using
    congrArg (Polynomial.aeval (aff a L x)) (bernsteinPolynomial.sum_smul ℝ N)

theorem sum_grid_mul_bern {N : ℕ} (hN : 1 ≤ N) {a L : ℝ} (hL : L ≠ 0) (x : R) :
    ∑ k ∈ range (N + 1), algebraMap ℝ R (grid a L N k) * bern N k a L x = x := by
  have hg (k : ℕ) : algebraMap ℝ R (grid a L N k) * bern N k a L x =
      algebraMap ℝ R a * bern N k a L x + algebraMap ℝ R (L / N) * ((k : R) * bern N k a L x) := by
    rw [grid, show (k : ℝ) * L / N = L / N * k by ring, map_add, map_mul, map_natCast]
    ring
  have h1 : algebraMap ℝ R (L / N) * (N : R) * algebraMap ℝ R L⁻¹ = 1 := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [← map_natCast (algebraMap ℝ R), ← map_mul, ← map_mul, div_mul_cancel₀ L hN',
      mul_inv_cancel₀ hL, map_one]
  rw [sum_congr rfl fun k _ ↦ hg k, sum_add_distrib, ← mul_sum, ← mul_sum, sum_bern,
    sum_natCast_mul_bern, aff]
  linear_combination (x - algebraMap ℝ R a) * h1

theorem tensor_grid_mul_grid {N : ℕ} (hN : 1 ≤ N) {a L : ℝ} (hL : L ≠ 0) (x y : R) :
    tensor N N (fun k l ↦ grid a L N k * grid a L N l) a L x y = x * y := by
  calc tensor N N (fun k l ↦ grid a L N k * grid a L N l) a L x y
      = (∑ k ∈ range (N + 1), algebraMap ℝ R (grid a L N k) * bern N k a L x) *
          ∑ l ∈ range (N + 1), algebraMap ℝ R (grid a L N l) * bern N l a L y := by
        simp only [tensor, sum_mul_sum, map_mul]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
    _ = x * y := by rw [sum_grid_mul_bern hN hL, sum_grid_mul_bern hN hL]

/-! ### Derivatives as finite differences -/

private theorem sum_sum_mul_eq_sum_mul_left (s t : Finset ℕ) (c : ℕ → ℕ → ℝ) (u v : ℕ → R) :
    ∑ k ∈ s, ∑ l ∈ t, algebraMap ℝ R (c k l) * (u k * v l) =
      ∑ k ∈ s, u k * ∑ l ∈ t, algebraMap ℝ R (c k l) * v l := by
  simp_rw [mul_sum]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

private theorem sum_sum_mul_eq_sum_mul_right (s t : Finset ℕ) (c : ℕ → ℕ → ℝ) (u v : ℕ → R) :
    ∑ k ∈ s, ∑ l ∈ t, algebraMap ℝ R (c k l) * (u k * v l) =
      ∑ l ∈ t, v l * ∑ k ∈ s, algebraMap ℝ R (c k l) * u k := by
  rw [sum_comm]
  simp_rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- The forward difference `c (k + 1) - c k` of a sequence. -/
private def fd (c : ℕ → ℝ) : ℕ → ℝ := fun k ↦ c (k + 1) - c k

private theorem iterate_fdx_apply (j : ℕ) (c : ℕ → ℕ → ℝ) (k l : ℕ) :
    (fdx^[j] c) k l = (fd^[j] fun k ↦ c k l) k := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

private theorem iterate_fdy_apply (m : ℕ) (c : ℕ → ℕ → ℝ) (k l : ℕ) :
    (fdy^[m] c) k l = (fd^[m] (c k)) l := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

open Polynomial in
/-- `∑ c_k B_{N,k}' = N ∑ (Δc)_k B_{N-1,k}`. -/
private theorem sum_C_mul_derivative_bernsteinPolynomial (N : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ range (N + 1), C (c k) * derivative (bernsteinPolynomial ℝ N k) =
      C (N : ℝ) * ∑ k ∈ range (N - 1 + 1), C (fd c k) * bernsteinPolynomial ℝ (N - 1) k := by
  cases N with
  | zero => simp [bernsteinPolynomial]
  | succ n =>
    have h1 (k : ℕ) : derivative (bernsteinPolynomial ℝ (n + 1) (k + 1)) =
        C ((n + 1 : ℕ) : ℝ) * (bernsteinPolynomial ℝ n k - bernsteinPolynomial ℝ n (k + 1)) := by
      rw [bernsteinPolynomial.derivative_succ, map_natCast, Nat.add_sub_cancel]
    have h0 : derivative (bernsteinPolynomial ℝ (n + 1) 0) =
        -(C ((n + 1 : ℕ) : ℝ) * bernsteinPolynomial ℝ n 0) := by
      rw [bernsteinPolynomial.derivative_zero, map_natCast, Nat.add_sub_cancel, neg_mul]
    have key : ∑ k ∈ range (n + 1), C (c (k + 1)) * bernsteinPolynomial ℝ n (k + 1) +
        C (c 0) * bernsteinPolynomial ℝ n 0 =
          ∑ k ∈ range (n + 1), C (c k) * bernsteinPolynomial ℝ n k := by
      rw [← sum_range_succ' (fun k ↦ C (c k) * bernsteinPolynomial ℝ n k), sum_range_succ,
        bernsteinPolynomial.eq_zero_of_lt ℝ n.lt_succ_self, mul_zero, add_zero]
    have e1 : ∑ k ∈ range (n + 1),
        C (c (k + 1)) * derivative (bernsteinPolynomial ℝ (n + 1) (k + 1)) =
          C ((n + 1 : ℕ) : ℝ) * (∑ k ∈ range (n + 1), C (c (k + 1)) * bernsteinPolynomial ℝ n k -
            ∑ k ∈ range (n + 1), C (c (k + 1)) * bernsteinPolynomial ℝ n (k + 1)) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun k _ ↦ by rw [h1]; ring
    have e2 : ∑ k ∈ range (n + 1), C (fd c k) * bernsteinPolynomial ℝ n k =
        ∑ k ∈ range (n + 1), C (c (k + 1)) * bernsteinPolynomial ℝ n k -
          ∑ k ∈ range (n + 1), C (c k) * bernsteinPolynomial ℝ n k := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by rw [fd, map_sub, sub_mul]
    rw [sum_range_succ' _ (n + 1), e1, h0, Nat.add_sub_cancel, e2]
    linear_combination (-C ((n + 1 : ℕ) : ℝ)) * key

open Polynomial in
/-- `∑ c_k B_{N,k}^{(j)} = (N)_j ∑ (Δʲc)_k B_{N-j,k}`. -/
private theorem sum_C_mul_iterate_derivative_bernsteinPolynomial (j N : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ range (N + 1), C (c k) * derivative^[j] (bernsteinPolynomial ℝ N k) =
      C (N.descFactorial j : ℝ) *
        ∑ k ∈ range (N - j + 1), C ((fd^[j] c) k) * bernsteinPolynomial ℝ (N - j) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hD (t : Finset ℕ) (r : ℕ → ℝ) (p : ℕ → ℝ[X]) :
        ∑ k ∈ t, C (r k) * derivative (p k) = derivative (∑ k ∈ t, C (r k) * p k) := by
      simp only [derivative_sum, derivative_C_mul]
    simp only [Function.iterate_succ_apply']
    rw [hD, ih, derivative_C_mul, ← hD, sum_C_mul_derivative_bernsteinPolynomial,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_add_eq]
    ring

private theorem sum_mul_bernD (j N : ℕ) (c : ℕ → ℝ) (a L : ℝ) (x : R) :
    ∑ k ∈ range (N + 1), algebraMap ℝ R (c k) * bernD j N k a L x =
      algebraMap ℝ R (N.descFactorial j : ℝ) *
        ∑ k ∈ range (N - j + 1), algebraMap ℝ R ((fd^[j] c) k) * bern (N - j) k a L x := by
  simpa only [map_sum, map_mul, Polynomial.aeval_C, bernD, bern] using
    congrArg (Polynomial.aeval (aff a L x)) (sum_C_mul_iterate_derivative_bernsteinPolynomial j N c)

/-- `∑ c B_{N,k}^{(j)} B_{N,l}^{(m)} = (N)_j (N)_m ∑ (Δ_x^j Δ_y^m c) B_{N-j,k} B_{N-m,l}`, with
the falling factorials `(N)_j = N (N - 1) ⋯ (N - j + 1)`. -/
theorem tensorD_eq (j m N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    tensorD j m N c a L x y =
      algebraMap ℝ R ((N.descFactorial j * N.descFactorial m : ℕ) : ℝ) *
        tensor (N - j) (N - m) (fdx^[j] (fdy^[m] c)) a L x y := by
  have hy (k : ℕ) : ∑ l ∈ range (N + 1), algebraMap ℝ R (c k l) * bernD m N l a L y =
      algebraMap ℝ R (N.descFactorial m : ℝ) * ∑ l ∈ range (N - m + 1),
        algebraMap ℝ R ((fdy^[m] c) k l) * bern (N - m) l a L y := by
    simp only [sum_mul_bernD m N (c k), iterate_fdy_apply]
  have hx (l : ℕ) : ∑ k ∈ range (N + 1), algebraMap ℝ R ((fdy^[m] c) k l) * bernD j N k a L x =
      algebraMap ℝ R (N.descFactorial j : ℝ) * ∑ k ∈ range (N - j + 1),
        algebraMap ℝ R ((fdx^[j] (fdy^[m] c)) k l) * bern (N - j) k a L x := by
    simp only [sum_mul_bernD j N (fun k ↦ (fdy^[m] c) k l), iterate_fdx_apply]
  calc tensorD j m N c a L x y
      = ∑ k ∈ range (N + 1), bernD j N k a L x *
          ∑ l ∈ range (N + 1), algebraMap ℝ R (c k l) * bernD m N l a L y :=
        sum_sum_mul_eq_sum_mul_left _ _ _ _ _
    _ = algebraMap ℝ R (N.descFactorial m : ℝ) * ∑ k ∈ range (N + 1), ∑ l ∈ range (N - m + 1),
          algebraMap ℝ R ((fdy^[m] c) k l) * (bernD j N k a L x * bern (N - m) l a L y) := by
        simp only [hy, mul_sum]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
    _ = algebraMap ℝ R (N.descFactorial m : ℝ) * ∑ l ∈ range (N - m + 1), bern (N - m) l a L y *
          ∑ k ∈ range (N + 1), algebraMap ℝ R ((fdy^[m] c) k l) * bernD j N k a L x := by
        rw [sum_sum_mul_eq_sum_mul_right]
    _ = _ := by
        simp only [hx, tensor, mul_sum, Nat.cast_mul, map_mul]
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-! #### Degree elevation -/

open Polynomial in
/-- Degree elevation: `B_{N-s,i} = ∑_{e ≤ s} C(N-s, i) C(s, e) / C(N, i + e) B_{N,i+e}`. -/
private theorem bernsteinPolynomial_sub_eq_sum {s N i : ℕ} (hs : s ≤ N) (hi : i ≤ N - s) :
    bernsteinPolynomial ℝ (N - s) i = ∑ e ∈ range (s + 1),
      C ((N - s).choose i * s.choose e / N.choose (i + e) : ℝ) *
        bernsteinPolynomial ℝ N (i + e) := by
  calc bernsteinPolynomial ℝ (N - s) i = bernsteinPolynomial ℝ (N - s) i * (X + (1 - X)) ^ s := by
        simp
    _ = _ := by
        rw [add_pow, mul_sum]
        refine sum_congr rfl fun e he ↦ ?_
        have he : e ≤ s := Nat.lt_succ_iff.1 (mem_range.1 he)
        have hc : (N.choose (i + e) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
        have hC : C ((N - s).choose i * s.choose e / N.choose (i + e) : ℝ) *
            (N.choose (i + e) : ℝ[X]) = ((N - s).choose i : ℝ[X]) * (s.choose e : ℝ[X]) := by
          rw [← map_natCast C, ← map_natCast C, ← map_natCast C, ← C_mul, ← C_mul,
            div_mul_cancel₀ _ hc]
        have hp : (1 - X : ℝ[X]) ^ (N - (i + e)) = (1 - X) ^ (N - s - i) * (1 - X) ^ (s - e) := by
          rw [← pow_add]
          congr 1
          omega
        rw [bernsteinPolynomial, bernsteinPolynomial, hp, pow_add]
        linear_combination (-(X ^ i * X ^ e * (1 - X) ^ (N - s - i) * (1 - X) ^ (s - e))) * hC

private theorem bern_sub_eq_sum {s N i : ℕ} (hs : s ≤ N) (hi : i ≤ N - s) (a L : ℝ) (x : R) :
    bern (N - s) i a L x = ∑ e ∈ range (s + 1),
      algebraMap ℝ R ((N - s).choose i * s.choose e / N.choose (i + e) : ℝ) *
        bern N (i + e) a L x := by
  rw [bern, bernsteinPolynomial_sub_eq_sum hs hi, map_sum]
  simp only [map_mul, Polynomial.aeval_C, bern]

/-- Reindexing `k = i + e` in a sum over `i ≤ N - s`, `e ≤ s`. -/
private theorem sum_sum_add_eq {M : Type*} [AddCommMonoid M] {s N : ℕ} (hs : s ≤ N)
    (G : ℕ → ℕ → M) (hG : ∀ k e, e ≤ s → e ≤ k → k ≤ N → N - s < k - e → G k e = 0) :
    ∑ i ∈ range (N - s + 1), ∑ e ∈ range (s + 1), G (i + e) e =
      ∑ k ∈ range (N + 1), ∑ e ∈ (range (s + 1)).filter (· ≤ k), G k e := by
  simp_rw [sum_filter]
  rw [sum_comm (s := range (N - s + 1)), sum_comm (s := range (N + 1))]
  refine sum_congr rfl fun e he ↦ ?_
  have he : e ≤ s := Nat.lt_succ_iff.1 (mem_range.1 he)
  have h1 : ∑ k ∈ range e, (if e ≤ k then G k e else 0) = 0 :=
    sum_eq_zero fun k hk ↦ ite_eq_right (by simp at hk; omega)
  have h2 : ∑ x ∈ range (s - e), (if e ≤ e + (N - s + 1 + x) then G (e + (N - s + 1 + x)) e
      else 0) = 0 := by
    refine sum_eq_zero fun x hx ↦ ?_
    simp only [mem_range] at hx
    rw [ite_eq_left (by omega)]
    exact hG _ _ he (by omega) (by omega) (by omega)
  rw [show N + 1 = e + (N - s + 1 + (s - e)) by omega, sum_range_add _ e,
    sum_range_add _ (N - s + 1), h1, h2, zero_add, add_zero]
  exact sum_congr rfl fun i _ ↦ by rw [ite_eq_left (by omega), add_comm i e]

private theorem sum_mul_bern_sub {s N : ℕ} (hs : s ≤ N) (d : ℕ → ℝ) (a L : ℝ) (x : R) :
    ∑ i ∈ range (N - s + 1), algebraMap ℝ R (d i) * bern (N - s) i a L x =
      ∑ k ∈ range (N + 1), algebraMap ℝ R (∑ e ∈ (range (s + 1)).filter (· ≤ k),
        ((N - s).choose (k - e) * s.choose e / N.choose k : ℝ) * d (k - e)) * bern N k a L x := by
  have h1 : ∀ i ∈ range (N - s + 1), algebraMap ℝ R (d i) * bern (N - s) i a L x =
      ∑ e ∈ range (s + 1), algebraMap ℝ R (((N - s).choose (i + e - e) * s.choose e /
        N.choose (i + e) : ℝ) * d (i + e - e)) * bern N (i + e) a L x := by
    intro i hi
    rw [bern_sub_eq_sum hs (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [Nat.add_sub_cancel, map_mul]
    ring
  rw [sum_congr rfl h1, sum_sum_add_eq hs (fun k e ↦ algebraMap ℝ R
      (((N - s).choose (k - e) * s.choose e / N.choose k : ℝ) * d (k - e)) * bern N k a L x)
      fun k e _ _ _ h ↦ by simp [Nat.choose_eq_zero_of_lt h]]
  simp only [map_sum, sum_mul]

private theorem tensor_sub_left {s N : ℕ} (hs : s ≤ N) (M : ℕ) (d : ℕ → ℕ → ℝ) (a L : ℝ)
    (x y : R) : tensor (N - s) M d a L x y = tensor N M (fun k l ↦
      ∑ e ∈ (range (s + 1)).filter (· ≤ k),
        ((N - s).choose (k - e) * s.choose e / N.choose k : ℝ) * d (k - e) l) a L x y := by
  simp only [tensor, sum_sum_mul_eq_sum_mul_right]
  exact sum_congr rfl fun l _ ↦ by rw [sum_mul_bern_sub hs (fun i ↦ d i l)]

private theorem tensor_sub_right {s M : ℕ} (hs : s ≤ M) (N : ℕ) (d : ℕ → ℕ → ℝ) (a L : ℝ)
    (x y : R) : tensor N (M - s) d a L x y = tensor N M (fun k l ↦
      ∑ e ∈ (range (s + 1)).filter (· ≤ l),
        ((M - s).choose (l - e) * s.choose e / M.choose l : ℝ) * d k (l - e)) a L x y := by
  simp only [tensor, sum_sum_mul_eq_sum_mul_left]
  exact sum_congr rfl fun k _ ↦ by rw [sum_mul_bern_sub hs (d k)]

private theorem mul_sum_eq_tensor (N M : ℕ) (r : ℝ) (h : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    algebraMap ℝ R r * ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
      algebraMap ℝ R (h k l) * (bern N k a L x * bern M l a L y) =
        tensor N M (fun k l ↦ r * h k l) a L x y := by
  simp only [tensor, mul_sum, map_mul, mul_assoc]

private theorem neg_mul_sum_eq_tensor (N M : ℕ) (r : ℝ) (h : ℕ → ℕ → ℝ) (a L : ℝ) (x y : R) :
    -(algebraMap ℝ R r * ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
      algebraMap ℝ R (h k l) * (bern N k a L x * bern M l a L y)) =
        tensor N M (fun k l ↦ -(r * h k l)) a L x y := by
  simp only [tensor, mul_sum, ← sum_neg_distrib, map_neg, map_mul, mul_assoc, neg_mul]

theorem tensorD_two_zero {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → ℝ) {a L : ℝ} (hL : L ≠ 0)
    (x y : R) :
    tensorD 2 0 N c a L x y = -(algebraMap ℝ R (L ^ 2) * ∑ k ∈ range (N + 1),
      ∑ l ∈ range (N + 1),
        algebraMap ℝ R (hessXX N c L k l) * (bern N k a L x * bern N l a L y)) := by
  rw [tensorD_eq, Function.iterate_zero_apply, Nat.sub_zero, tensor_sub_left hN,
    tensor, mul_sum_eq_tensor, neg_mul_sum_eq_tensor]
  congr 1
  funext k l
  simp only [hessXX, Nat.reduceAdd, Nat.descFactorial_zero, mul_one]
  rw [Nat.cast_descFactorial_two]
  field_simp

theorem tensorD_zero_two {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → ℝ) {a L : ℝ} (hL : L ≠ 0)
    (x y : R) :
    tensorD 0 2 N c a L x y = -(algebraMap ℝ R (L ^ 2) * ∑ k ∈ range (N + 1),
      ∑ l ∈ range (N + 1),
        algebraMap ℝ R (hessYY N c L k l) * (bern N k a L x * bern N l a L y)) := by
  rw [tensorD_eq, Function.iterate_zero_apply, Nat.sub_zero,
    tensor_sub_right hN, tensor, mul_sum_eq_tensor, neg_mul_sum_eq_tensor]
  congr 1
  funext k l
  simp only [hessYY, Nat.reduceAdd, Nat.descFactorial_zero, one_mul]
  rw [Nat.cast_descFactorial_two]
  field_simp

private theorem cast_choose_one {e k : ℕ} (he : e ∈ (range 2).filter (· ≤ k)) :
    ((1 : ℕ).choose e : ℝ) = 1 := by
  have : e < 2 := mem_range.1 (mem_filter.1 he).1
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  all_goals simp

theorem tensorD_one_one {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℕ → ℝ) {a L : ℝ} (hL : L ≠ 0)
    (x y : R) :
    tensorD 1 1 N c a L x y = algebraMap ℝ R (L ^ 2) * ∑ k ∈ range (N + 1),
      ∑ l ∈ range (N + 1),
        algebraMap ℝ R (hessXY N c L k l) * (bern N k a L x * bern N l a L y) := by
  rw [tensorD_eq, Function.iterate_one, Function.iterate_one, tensor_sub_left hN,
    tensor_sub_right hN, tensor, mul_sum_eq_tensor, mul_sum_eq_tensor]
  congr 1
  funext k l
  simp only [hessXY, Nat.reduceAdd, Nat.descFactorial_one, Nat.cast_mul, mul_sum]
  rw [sum_comm (s := (range 2).filter (· ≤ l))]
  refine sum_congr rfl fun e he ↦ sum_congr rfl fun d hd ↦ ?_
  rw [cast_choose_one he, cast_choose_one hd]
  field_simp

/-! ### The coefficients of the Hessian are averages -/

/-- The elevation weights `C(N - s, k - e) C(s, e) / C(N, k)`, `e ≤ min(s, k)`, sum to `1`. -/
private theorem sum_choose_mul_choose_div {s N k : ℕ} (hs : s ≤ N) (hk : k ≤ N) :
    ∑ e ∈ (range (s + 1)).filter (· ≤ k),
      ((N - s).choose (k - e) * s.choose e / N.choose k : ℝ) = 1 := by
  have hc : (N.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [← sum_div, div_eq_one_iff_eq hc]
  have hV : N.choose k = ∑ e ∈ range (k + 1), s.choose e * (N - s).choose (k - e) := by
    have := Nat.add_choose_eq s (N - s) k
    rwa [Nat.add_sub_of_le hs,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ s.choose i * (N - s).choose j)]
      at this
  rw [hV, Nat.cast_sum]
  refine (sum_subset (fun e he ↦ ?_) fun e he he' ↦ ?_).trans (sum_congr rfl fun e _ ↦ ?_)
  · simp only [mem_filter, mem_range] at he ⊢
    omega
  · simp only [mem_filter, mem_range, not_and, not_le] at he he'
    rw [Nat.choose_eq_zero_of_lt (show s < e by omega)]
    simp
  · push_cast
    ring

private theorem le_sum_mul {T : Finset ℕ} {w f : ℕ → ℝ} {b : ℝ} (hw : ∀ e ∈ T, 0 ≤ w e)
    (h1 : ∑ e ∈ T, w e = 1) (h : ∀ e ∈ T, w e ≠ 0 → b ≤ f e) : b ≤ ∑ e ∈ T, w e * f e := by
  calc b = ∑ e ∈ T, w e * b := by rw [← sum_mul, h1, one_mul]
    _ ≤ ∑ e ∈ T, w e * f e := sum_le_sum fun e he ↦ by
        rcases eq_or_ne (w e) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (h e he h0) (hw e he)

private theorem sum_mul_le {T : Finset ℕ} {w f : ℕ → ℝ} {b : ℝ} (hw : ∀ e ∈ T, 0 ≤ w e)
    (h1 : ∑ e ∈ T, w e = 1) (h : ∀ e ∈ T, w e ≠ 0 → f e ≤ b) : ∑ e ∈ T, w e * f e ≤ b := by
  calc ∑ e ∈ T, w e * f e ≤ ∑ e ∈ T, w e * b := sum_le_sum fun e he ↦ by
        rcases eq_or_ne (w e) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (h e he h0) (hw e he)
    _ = b := by rw [← sum_mul, h1, one_mul]

/-- Second differences: `(1 - 1/N) m ≤ N (N - 1)/L² · ∑ w (-Δ²)` from `(L/N)² m ≤ -Δ²`. -/
private theorem le_mul_sum_two {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : k ≤ N)
    {m : ℝ} {D : ℕ → ℝ} (h : ∀ e ≤ 2, e ≤ k → k - e + 2 ≤ N → (L / N) ^ 2 * m ≤ -D e) :
    (1 - 1 / (N : ℝ)) * m ≤ -((N : ℝ) * (N - 1) / L ^ 2) * ∑ e ∈ (range 3).filter (· ≤ k),
      ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * D e := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : (L / N) ^ 2 * m ≤ ∑ e ∈ (range 3).filter (· ≤ k),
      ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * -D e := by
    refine le_sum_mul (fun e _ ↦ by positivity) (sum_choose_mul_choose_div hN hk)
      fun e he hw ↦ ?_
    simp only [mem_filter, mem_range] at he
    have hke : k - e ≤ N - 2 := by
      by_contra h'
      exact hw (by rw [Nat.choose_eq_zero_of_lt (not_le.1 h')]; simp)
    exact h e (by omega) he.2 (by omega)
  calc (1 - 1 / (N : ℝ)) * m = ((N : ℝ) * (N - 1) / L ^ 2) * ((L / N) ^ 2 * m) := by
        field_simp
    _ ≤ ((N : ℝ) * (N - 1) / L ^ 2) * ∑ e ∈ (range 3).filter (· ≤ k),
          ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * -D e :=
        mul_le_mul_of_nonneg_left hS (div_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg L))
    _ = _ := by simp only [mul_neg, sum_neg_distrib, neg_mul]

theorem le_hessXX {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) {k l : ℕ}
    (hk : k ≤ N) {m : ℝ}
    (h : ∀ e ≤ 2, e ≤ k → k - e + 2 ≤ N → (L / N) ^ 2 * m ≤ -(fdx^[2] c) (k - e) l) :
    (1 - 1 / (N : ℝ)) * m ≤ hessXX N c L k l :=
  le_mul_sum_two hN hL hk (D := fun e ↦ (fdx^[2] c) (k - e) l) h

theorem le_hessYY {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) {k l : ℕ}
    (hl : l ≤ N) {m : ℝ}
    (h : ∀ e ≤ 2, e ≤ l → l - e + 2 ≤ N → (L / N) ^ 2 * m ≤ -(fdy^[2] c) k (l - e)) :
    (1 - 1 / (N : ℝ)) * m ≤ hessYY N c L k l :=
  le_mul_sum_two hN hL hl (D := fun e ↦ (fdy^[2] c) k (l - e)) h

/-- The weights `C(N - 1, k - e)/C(N, k)`, `e ≤ min(1, k)`, sum to `1`. -/
private theorem sum_choose_div {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    ∑ e ∈ (range 2).filter (· ≤ k), ((N - 1).choose (k - e) / N.choose k : ℝ) = 1 := by
  rw [← sum_choose_mul_choose_div hN hk]
  exact sum_congr rfl fun e he ↦ by rw [cast_choose_one he, mul_one]

/-- First differences: `∑ w D ∈ [0, B]` from `D ∈ [0, B]` at the valid indices. -/
private theorem sum_choose_div_mul_mem {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) {D : ℕ → ℝ} {B : ℝ}
    (h : ∀ e ≤ 1, e ≤ k → k - e + 1 ≤ N → 0 ≤ D e ∧ D e ≤ B) :
    0 ≤ ∑ e ∈ (range 2).filter (· ≤ k), ((N - 1).choose (k - e) / N.choose k : ℝ) * D e ∧
      ∑ e ∈ (range 2).filter (· ≤ k), ((N - 1).choose (k - e) / N.choose k : ℝ) * D e ≤ B := by
  have hv : ∀ e ∈ (range 2).filter (· ≤ k), ((N - 1).choose (k - e) / N.choose k : ℝ) ≠ 0 →
      0 ≤ D e ∧ D e ≤ B := by
    intro e he hw
    simp only [mem_filter, mem_range] at he
    have hke : k - e ≤ N - 1 := by
      by_contra h'
      exact hw (by rw [Nat.choose_eq_zero_of_lt (not_le.1 h')]; simp)
    exact h e (by omega) he.2 (by omega)
  exact ⟨le_sum_mul (fun e _ ↦ by positivity) (sum_choose_div hN hk) fun e he hw ↦ (hv e he hw).1,
    sum_mul_le (fun e _ ↦ by positivity) (sum_choose_div hN hk) fun e he hw ↦ (hv e he hw).2⟩

theorem hessXY_mem {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) {k l : ℕ}
    (hk : k ≤ N) (hl : l ≤ N) {M : ℝ}
    (h : ∀ e ≤ 1, ∀ d ≤ 1, e ≤ k → d ≤ l → k - e + 1 ≤ N → l - d + 1 ≤ N →
      0 ≤ fdx (fdy c) (k - e) (l - d) ∧ fdx (fdy c) (k - e) (l - d) ≤ (L / N) ^ 2 * M) :
    0 ≤ hessXY N c L k l ∧ hessXY N c L k l ≤ M := by
  have hH : hessXY N c L k l = ((N : ℝ) ^ 2 / L ^ 2) * ∑ e ∈ (range 2).filter (· ≤ k),
      ((N - 1).choose (k - e) / N.choose k : ℝ) * ∑ d ∈ (range 2).filter (· ≤ l),
        ((N - 1).choose (l - d) / N.choose l : ℝ) * fdx (fdy c) (k - e) (l - d) := by
    rw [hessXY]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun d _ ↦ by ring
  have hS := sum_choose_div_mul_mem hN hk fun e he hek hekN ↦
    sum_choose_div_mul_mem hN hl fun d hd hdl hdlN ↦ h e he d hd hek hdl hekN hdlN
  have hP : 0 ≤ (N : ℝ) ^ 2 / L ^ 2 := by positivity
  rw [hH]
  refine ⟨mul_nonneg hP hS.1, (mul_le_mul_of_nonneg_left hS.2 hP).trans_eq ?_⟩
  have hN' : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Nonnegativity and Jensen's inequality -/

theorem bern_nonneg {N k : ℕ} {a L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Icc a (a + L)) :
    0 ≤ bern N k a L x := by
  have ht : aff a L x = (x - a) / L := by simp [aff, div_eq_inv_mul]
  have ht0 : 0 ≤ aff a L x := by rw [ht]; exact div_nonneg (by linarith [hx.1]) hL.le
  have ht1 : aff a L x ≤ 1 := by rw [ht, div_le_one hL]; linarith [hx.2]
  rw [bern_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
    (pow_nonneg (sub_nonneg.2 ht1) _)

/-- A tensor Bernstein polynomial with nonnegative grid values is nonnegative on the box. -/
theorem tensor_nonneg {N M : ℕ} {c : ℕ → ℕ → ℝ} {a L x y : ℝ} (hL : 0 < L)
    (hc : ∀ k ≤ N, ∀ l ≤ M, 0 ≤ c k l) (hx : x ∈ Set.Icc a (a + L))
    (hy : y ∈ Set.Icc a (a + L)) : 0 ≤ tensor N M c a L x y :=
  sum_nonneg fun k hk ↦ sum_nonneg fun l hl ↦ mul_nonneg
    (hc k (Nat.lt_succ_iff.1 (mem_range.1 hk)) l (Nat.lt_succ_iff.1 (mem_range.1 hl)))
    (mul_nonneg (bern_nonneg hL hx) (bern_nonneg hL hy))

private theorem grid_mem {a L : ℝ} (hL : 0 < L) {N k : ℕ} (hN : 1 ≤ N) (hk : k ∈ range (N + 1)) :
    grid a L N k ∈ Set.Icc a (a + L) := by
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 ≤ k * L / N := by positivity
  have h2 : k * L / N ≤ L := by rw [div_le_iff₀ hN']; nlinarith
  exact ⟨by rw [grid]; linarith, by rw [grid]; linarith⟩

theorem sum_mul_bern_le_of_concaveOn {g : ℝ → ℝ} {a L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hg : ConcaveOn ℝ (Set.Icc a (a + L)) g) {x : ℝ} (hx : x ∈ Set.Icc a (a + L)) :
    ∑ k ∈ range (N + 1), g (grid a L N k) * bern N k a L x ≤ g x := by
  have hsum : ∑ k ∈ range (N + 1), bern N k a L x • grid a L N k = x :=
    (sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm, Algebra.algebraMap_self_apply]).trans
      (sum_grid_mul_bern hN hL.ne' x)
  calc ∑ k ∈ range (N + 1), g (grid a L N k) * bern N k a L x
      = ∑ k ∈ range (N + 1), bern N k a L x • g (grid a L N k) :=
        sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]
    _ ≤ g (∑ k ∈ range (N + 1), bern N k a L x • grid a L N k) :=
        hg.le_map_sum (fun k _ ↦ bern_nonneg hL hx) (sum_bern N a L x)
          fun k hk ↦ grid_mem hL hN hk
    _ = g x := by rw [hsum]

theorem tensor_le_of_concaveOn {J : ℝ → ℝ → ℝ} {a L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hJx : ∀ y ∈ Set.Icc a (a + L), ConcaveOn ℝ (Set.Icc a (a + L)) fun x ↦ J x y)
    (hJy : ∀ x ∈ Set.Icc a (a + L), ConcaveOn ℝ (Set.Icc a (a + L)) (J x)) {x y : ℝ}
    (hx : x ∈ Set.Icc a (a + L)) (hy : y ∈ Set.Icc a (a + L)) :
    tensor N N (fun k l ↦ J (grid a L N k) (grid a L N l)) a L x y ≤ J x y := by
  calc tensor N N (fun k l ↦ J (grid a L N k) (grid a L N l)) a L x y
      = ∑ k ∈ range (N + 1), bern N k a L x *
          ∑ l ∈ range (N + 1), J (grid a L N k) (grid a L N l) * bern N l a L y :=
        sum_sum_mul_eq_sum_mul_left _ _ _ _ _
    _ ≤ ∑ k ∈ range (N + 1), bern N k a L x * J (grid a L N k) y :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (sum_mul_bern_le_of_concaveOn hL hN (hJy _ (grid_mem hL hN hk)) hy) (bern_nonneg hL hx)
    _ = ∑ k ∈ range (N + 1), J (grid a L N k) y * bern N k a L x :=
        sum_congr rfl fun k _ ↦ mul_comm _ _
    _ ≤ J x y := sum_mul_bern_le_of_concaveOn hL hN (hJx y hy) hx

end MIS

/-! ### Sum-of-squares proofs -/

namespace Derives

open MvPolynomial MIS

variable {σ : Type*} {A : System σ}

/-- `B_{N,k}(x) = C(N, k) L⁻ᴺ (x - a)^k (a + L - x)^(N-k)` in polynomials. -/
private theorem bern_eq_C_mul {a L : ℝ} (hL : L ≠ 0) {N k : ℕ} (hk : k ≤ N)
    (x : MvPolynomial σ ℝ) : MIS.bern N k a L x =
      C ((N.choose k : ℝ) * L⁻¹ ^ N) * ((x - C a) ^ k * (C (a + L) - x) ^ (N - k)) := by
  have haff : aff a L x = C L⁻¹ * (x - C a) := by rw [aff, MvPolynomial.algebraMap_eq]
  have h : C L⁻¹ * C (a + L) = (1 : MvPolynomial σ ℝ) + C L⁻¹ * C a := by
    rw [← C_mul, ← C_mul, ← C_1, ← C_add, mul_add, inv_mul_cancel₀ hL, add_comm]
  have h1 : 1 - aff a L x = C L⁻¹ * (C (a + L) - x) := by
    rw [haff]
    linear_combination -h
  have hpow : L⁻¹ ^ N = L⁻¹ ^ k * L⁻¹ ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [bern_eq, h1, haff, mul_pow, mul_pow, hpow, map_mul, map_mul, map_pow, map_pow, map_natCast]
  ring

/-- A Bernstein basis polynomial at a point of the box: from proofs of `x - a ≥ 0` and
`a + L - x ≥ 0` of degree `d`, with at most `q₀` hypotheses in each term of the proof, and sizes
`s₁`,
`s₂`. -/
theorem bern {x : MvPolynomial σ ℝ} {a L s₁ s₂ : ℝ} (hL : 0 < L) {d q₀ : ℕ}
    (h₁ : Derives A d q₀ s₁ (x - C a)) (h₂ : Derives A d q₀ s₂ (C (a + L) - x)) {N k : ℕ}
    (hk : k ≤ N) :
    Derives A (N * d) (2 * q₀) (N.choose k * (s₁ / L) ^ k * (s₂ / L) ^ (N - k))
      (MIS.bern N k a L x) := by
  have hc : 0 ≤ (N.choose k : ℝ) * L⁻¹ ^ N := by positivity
  have hq (n : ℕ) : n % 2 * q₀ ≤ q₀ :=
    mul_le_of_le_one_left (Nat.zero_le _) (Nat.lt_succ_iff.1 (Nat.mod_lt n two_pos))
  have hZ : (N.choose k : ℝ) * L⁻¹ ^ N * (s₁ ^ k * s₂ ^ (N - k)) =
      N.choose k * (s₁ / L) ^ k * (s₂ / L) ^ (N - k) := by
    rw [show L⁻¹ ^ N = L⁻¹ ^ k * L⁻¹ ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hk],
      div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    ring
  have h := ((h₁.pow k).mul (h₂.pow (N - k))).C_mul hc
  refine (((h.mono_size hZ.le).mono_degree (Nat.le_of_eq ?_)).mono_width ?_).congr
    (bern_eq_C_mul hL.ne' hk x).symm
  · rw [← add_mul, Nat.add_sub_of_le hk]
  · exact (add_le_add (hq k) (hq (N - k))).trans (by omega)

/-- A tensor Bernstein polynomial with grid values in `[0, B]`, at a point of the box. -/
theorem tensor_of_nonneg {x y : MvPolynomial σ ℝ} {a L s₁ s₂ s₃ s₄ B : ℝ} (hL : 0 < L)
    {d q₀ : ℕ} (hx₁ : Derives A d q₀ s₁ (x - C a)) (hx₂ : Derives A d q₀ s₂ (C (a + L) - x))
    (hy₁ : Derives A d q₀ s₃ (y - C a)) (hy₂ : Derives A d q₀ s₄ (C (a + L) - y)) {N M : ℕ}
    {c : ℕ → ℕ → ℝ} (hc : ∀ k ≤ N, ∀ l ≤ M, 0 ≤ c k l ∧ c k l ≤ B) :
    Derives A ((N + M) * d) (4 * q₀) (B * ((s₁ + s₂) / L) ^ N * ((s₃ + s₄) / L) ^ M)
      (MIS.tensor N M c a L x y) := by
  have hZ (n : ℕ) (t₁ t₂ : ℝ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (t₁ / L) ^ k *
      (t₂ / L) ^ (n - k) = ((t₁ + t₂) / L) ^ n := by
    rw [add_div, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have e : MIS.tensor N M c a L x y = ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (M + 1),
      C (c k l) * (MIS.bern N k a L x * MIS.bern M l a L y) := by
    rw [MIS.tensor, MvPolynomial.algebraMap_eq]
  have hsum : Derives A ((N + M) * d) (4 * q₀)
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (M + 1),
        B * (N.choose k * (s₁ / L) ^ k * (s₂ / L) ^ (N - k) *
          (M.choose l * (s₃ / L) ^ l * (s₄ / L) ^ (M - l))))
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (M + 1),
        C (c k l) * (MIS.bern N k a L x * MIS.bern M l a L y)) := by
    refine Derives.sum _ fun k hk ↦ Derives.sum _ fun l hl ↦ ?_
    have hkN := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hlM := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hb := (Derives.bern hL hx₁ hx₂ hkN).mul (Derives.bern hL hy₁ hy₂ hlM)
    exact (((hb.C_mul (hc k hkN l hlM).1).mono_size (mul_le_mul_of_nonneg_right
      (hc k hkN l hlM).2 hb.size_nonneg)).mono_degree (add_mul N M d).ge).mono_width (by omega)
  refine (hsum.mono_size (le_of_eq ?_)).congr e.symm
  rw [← hZ N s₁ s₂, ← hZ M s₃ s₄, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

end Derives

end SoS
