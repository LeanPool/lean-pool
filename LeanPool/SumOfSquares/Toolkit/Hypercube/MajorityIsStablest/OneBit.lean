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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Taylor
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# The one-bit inequality

For grid values `c` on `[a, a + L]` and the tensor Bernstein polynomial `P` of degree `(N, N)`,
the endpoints `x₊ = X 0`, `x₋ = X 1`, `y₊ = X 2`, `y₋ = X 3` of the box (`SoS.MIS.endpointBox`),
and `A = (x₊ + x₋)/2`, `u = (x₊ - x₋)/2`, `B = (y₊ + y₋)/2`, `v = (y₊ - y₋)/2`, the average of
`P` at the four corners under a pair of `q`-correlated signs is at most
`P(A, B) + C (u⁴ + v⁴)` (`SoS.Derives.one_bit`), when

* the Hessian `[[P_xx, q P_xy], [q P_xy, P_yy]]` has negative semidefinite coefficient matrices
  in the basis `B_{N,k}(x) B_{N,l}(y)` (`0 < Ã, C_tilde` and `q² B_tilde² ≤ Ã C_tilde` for `Ã =
  hessXX`,
  `B_tilde = hessXY`, `C_tilde = hessYY`), and
* the fourth differences satisfy `|Δ_x^j Δ_y^{4-j} c| ≤ (L/N)⁴ Mⱼ` with `M₀ = M₄`, `M₁ = M₃`, and
  `C = (M₄ + 4 M₃ + 3 M₂)/24`;

from the eight endpoint constraints, in degree `2N + 2`, with at most eight hypotheses in each
term of the proof, and size `(16 N²/L² + 4 C) (4/L + 2)^{2N}` (`SoS.MIS.oneBitSize`).

**Proof.** Along each segment `z ↦ (A + z εu, B + z ε'v)`, Taylor's formula of order three with
integral remainder. The averages over the signs `ε, ε'` with `E[ε ε'] = q` cancel the first and
third orders and leave `½ (P_xx u² + 2q P_xy uv + P_yy v²)` at order two, which is
`-½ ∑ B_{N,k}(A) B_{N,l}(B) (Ã u² - 2q B_tilde uv + C_tilde v²)`, a sum of squares times products
of box
constraints at the midpoint. The remainder is `𝒥((1 - z)³ g''''(z))/6`, where `g''''` is a
combination of
the fourth differences of `c` in the bases of degree `(N - j, N - 4 + j)`; with
`Wⱼ = (j u⁴ + (4 - j) v⁴)/4` and the sums of squares `Wⱼ ± uʲ v⁴⁻ʲ`, each term
`Mⱼ Wⱼ - γ uʲ v⁴⁻ʲ` for `|γ| ≤ Mⱼ` is a nonnegative combination of them, and
`𝒥((1 - z)³ B B) ≥ 0` is proved from the endpoint constraints
(`SoS.Derives.integral_bern_mul_bern`). Summing, `∑ⱼ C(4, j) Mⱼ Wⱼ = 24 C (u⁴ + v⁴)` and
`𝒥((1 - z)³) = 1/4`.
-/

@[expose] public section

namespace SoS

namespace MIS

open MvPolynomial Finset

/-- The endpoint constraints `X i - a ≥ 0`, `b - X i ≥ 0` for the endpoints
`x₊ = X 0`, `x₋ = X 1`, `y₊ = X 2`, `y₋ = X 3`. -/
noncomputable def endpointBox (a b : ℝ) : System (Fin 4) :=
  System.ineqs (Set.range (fun i : Fin 4 ↦ X i - C a) ∪ Set.range fun i : Fin 4 ↦ C b - X i)

/-- `P(A, B) + C (u⁴ + v⁴) - E_{ε ∼_q ε'} P(A + ε u, B + ε' v)`, the polynomial of the one-bit
inequality, in the endpoints. The sign `(-1)^s` of the bit `s` picks `x₊` for `s = false`. -/
noncomputable def oneBitTarget (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q Cst : ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  tensor N N c a L (C (1 / 2) * (X 0 + X 1)) (C (1 / 2) * (X 2 + X 3)) +
    C Cst * ((C (1 / 2) * (X 0 - X 1)) ^ 4 + (C (1 / 2) * (X 2 - X 3)) ^ 4) -
    ∑ s : Bool, ∑ s' : Bool, C ((1 + q * Cube.sgn s * Cube.sgn s') / 4) *
      tensor N N c a L (X (if s then 1 else 0)) (X (if s' then 3 else 2))

/-- The size `(16 N²/L² + 4 C) (4/L + 2)^{2N}` of the one-bit proof. -/
noncomputable def oneBitSize (N : ℕ) (L Cst : ℝ) : ℝ :=
  (16 * N ^ 2 / L ^ 2 + 4 * Cst) * (4 / L + 2) ^ (2 * N)

section

/-! ### Notation for the proof of the one-bit inequality -/

/-- The midpoint `A = (x₊ + x₋)/2`. -/
private noncomputable def midX : MvPolynomial (Fin 4) ℝ := C (1 / 2) * (X 0 + X 1)

/-- The midpoint `B = (y₊ + y₋)/2`. -/
private noncomputable def midY : MvPolynomial (Fin 4) ℝ := C (1 / 2) * (X 2 + X 3)

/-- The half-width `u = (x₊ - x₋)/2`. -/
private noncomputable def halfX : MvPolynomial (Fin 4) ℝ := C (1 / 2) * (X 0 - X 1)

/-- The half-width `v = (y₊ - y₋)/2`. -/
private noncomputable def halfY : MvPolynomial (Fin 4) ℝ := C (1 / 2) * (X 2 - X 3)

/-- The direction `(-1)^s u` towards the endpoint of the bit `s`. -/
private noncomputable def dirX (s : Bool) : MvPolynomial (Fin 4) ℝ :=
  C (Cube.sgn s / 2) * (X 0 - X 1)

/-- The direction `(-1)^s v` towards the endpoint of the bit `s`. -/
private noncomputable def dirY (s : Bool) : MvPolynomial (Fin 4) ℝ :=
  C (Cube.sgn s / 2) * (X 2 - X 3)

/-- The probability `(1 + q (-1)^s (-1)^{s'})/4` of a pair of `q`-correlated bits. -/
private noncomputable def wt (q : ℝ) (s s' : Bool) : ℝ := (1 + q * Cube.sgn s * Cube.sgn s') / 4

/-- The value at `0` of the `i`-th derivative along the segment in direction `(d, e)`, for the
values `T j m` of the partial derivatives `∂ʲ_t ∂ᵐ_u P` at the midpoint. -/
private noncomputable def dval (L : ℝ) (T : ℕ → ℕ → MvPolynomial (Fin 4) ℝ) (i : ℕ)
    (d e : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ j ∈ range (i + 1), (i.choose j : MvPolynomial (Fin 4) ℝ) * C (L⁻¹ ^ i) * d ^ j *
    e ^ (i - j) * T j (i - j)

/-- The Taylor remainder `𝒥((1 - z)³ g''''(z))` along the segment in direction `(d, e)`. -/
private noncomputable def rem (N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (d e : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  Beta.integral ((1 - Polynomial.X) ^ 3 *
    Polynomial.derivative^[4] (tensor N N c a L (line midX d) (line midY e)))

/-! ### Corners and Taylor's formula -/

private theorem X_eq_midX_add_dirX (s : Bool) :
    (X (if s then 1 else 0) : MvPolynomial (Fin 4) ℝ) = midX + dirX s := by
  cases s
  · simp only [Bool.false_eq_true, ite_false, midX, dirX, Cube.sgn]
    linear_combination (-X 0 : MvPolynomial (Fin 4) ℝ) * C_half_mul_two
  · simp only [ite_true, midX, dirX, Cube.sgn]
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, map_neg]
    linear_combination (-X 1 : MvPolynomial (Fin 4) ℝ) * C_half_mul_two

private theorem X_eq_midY_add_dirY (s : Bool) :
    (X (if s then 3 else 2) : MvPolynomial (Fin 4) ℝ) = midY + dirY s := by
  cases s
  · simp only [Bool.false_eq_true, ite_false, midY, dirY, Cube.sgn]
    linear_combination (-X 2 : MvPolynomial (Fin 4) ℝ) * C_half_mul_two
  · simp only [ite_true, midY, dirY, Cube.sgn]
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, map_neg]
    linear_combination (-X 3 : MvPolynomial (Fin 4) ℝ) * C_half_mul_two

private theorem dirX_eq (s : Bool) : dirX s = C (Cube.sgn s) * halfX := by
  rw [dirX, halfX, ← mul_assoc, ← map_mul, div_eq_mul_one_div]

private theorem dirY_eq (s : Bool) : dirY s = C (Cube.sgn s) * halfY := by
  rw [dirY, halfY, ← mul_assoc, ← map_mul, div_eq_mul_one_div]

private theorem sgn_eq (s : Bool) : Cube.sgn s = 1 ∨ Cube.sgn s = -1 := by
  cases s <;> simp [Cube.sgn]

/-- Taylor's formula along the segment from the midpoint in direction `(d, e)`. -/
private theorem tensor_add_eq (N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (d e : MvPolynomial (Fin 4) ℝ) :
    tensor N N c a L (midX + d) (midY + e) = tensor N N c a L midX midY +
      dval L (fun i j ↦ tensorD i j N c a L midX midY) 1 d e +
      C 2⁻¹ * dval L (fun i j ↦ tensorD i j N c a L midX midY) 2 d e +
      C 6⁻¹ * dval L (fun i j ↦ tensorD i j N c a L midX midY) 3 d e +
      C 6⁻¹ * rem N c a L d e := by
  have hd : ∀ i, (Polynomial.derivative^[i] (tensor N N c a L (line midX d) (line midY e))).eval 0 =
      dval L (fun i j ↦ tensorD i j N c a L midX midY) i d e := by
    intro i
    rw [iterate_derivative_tensor_line, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_tensorD_line, MvPolynomial.algebraMap_eq]
    simp only [zero_mul, add_zero]
  have h := taylor_three (tensor N N c a L (line midX d) (line midY e))
  rw [eval_tensor_line, eval_tensor_line, one_mul, one_mul, zero_mul, zero_mul, add_zero,
    add_zero, show Polynomial.derivative (tensor N N c a L (line midX d) (line midY e)) =
      Polynomial.derivative^[1] (tensor N N c a L (line midX d) (line midY e)) from rfl,
    hd, hd, hd, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul] at h
  rw [h, rem]

/-- The derivatives of orders `1` to `3` at a corner, collected by the signs. -/
private theorem dval_corner {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (L : ℝ)
    (T : ℕ → ℕ → MvPolynomial (Fin 4) ℝ) (u v : MvPolynomial (Fin 4) ℝ) :
    dval L T 1 (C σ * u) (C σ' * v) + C 2⁻¹ * dval L T 2 (C σ * u) (C σ' * v) +
        C 6⁻¹ * dval L T 3 (C σ * u) (C σ' * v) =
      C 2⁻¹ * (u ^ 2 * (C (L⁻¹ ^ 2) * T 2 0) + v ^ 2 * (C (L⁻¹ ^ 2) * T 0 2)) +
      C σ * (C (L⁻¹ ^ 1) * u * T 1 0 +
        C 6⁻¹ * (C (L⁻¹ ^ 3) * (u ^ 3 * T 3 0 + 3 * u * v ^ 2 * T 1 2))) +
      C σ' * (C (L⁻¹ ^ 1) * v * T 0 1 +
        C 6⁻¹ * (C (L⁻¹ ^ 3) * (v ^ 3 * T 0 3 + 3 * u ^ 2 * v * T 2 1))) +
      C σ * C σ' * (C 2⁻¹ * (2 * (u * v) * (C (L⁻¹ ^ 2) * T 1 1))) := by
  simp only [dval, sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self]
  norm_num [Nat.choose]
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp only [map_one, map_neg] <;> ring

/-! ### Averaging over the corners -/

private theorem sum_wt (q : ℝ) : ∑ s : Bool, ∑ s' : Bool, wt q s s' = 1 := by
  simp only [Fintype.sum_bool, wt, Cube.sgn]
  norm_num
  ring

/-- Averaging over a pair of `q`-correlated signs: the terms of odd degree in the signs cancel and
`E[(-1)^s (-1)^{s'}] = q`. -/
private theorem sum_C_wt_mul (q : ℝ) (P₀ P₁ P₂ P₃ : MvPolynomial (Fin 4) ℝ)
    (F : Bool → Bool → MvPolynomial (Fin 4) ℝ) :
    ∑ s, ∑ s', C (wt q s s') * (P₀ + C (Cube.sgn s) * P₁ + C (Cube.sgn s') * P₂ +
        C (Cube.sgn s) * C (Cube.sgn s') * P₃ + F s s') =
      P₀ + C q * P₃ + ∑ s, ∑ s', C (wt q s s') * F s s' := by
  have key : ∀ s s', C (wt q s s') * (P₀ + C (Cube.sgn s) * P₁ + C (Cube.sgn s') * P₂ +
      C (Cube.sgn s) * C (Cube.sgn s') * P₃ + F s s') =
        C (wt q s s') * P₀ + C (wt q s s' * Cube.sgn s) * P₁ +
          C (wt q s s' * Cube.sgn s') * P₂ +
          C (wt q s s' * (Cube.sgn s * Cube.sgn s')) * P₃ + C (wt q s s') * F s s' := by
    intro s s'
    simp only [map_mul]
    ring
  have h₁ : ∑ s : Bool, (∑ s' : Bool, wt q s s') * Cube.sgn s = 0 := by
    simp only [Fintype.sum_bool, wt, Cube.sgn]
    norm_num
    ring
  have h₂ : ∑ s : Bool, ∑ s' : Bool, wt q s s' * Cube.sgn s' = 0 := by
    simp only [Fintype.sum_bool, wt, Cube.sgn]
    norm_num
  have h₃ : ∑ s : Bool, ∑ s' : Bool, wt q s s' * (Cube.sgn s * Cube.sgn s') = q := by
    simp only [Fintype.sum_bool, wt, Cube.sgn]
    norm_num
    ring
  simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, sum_wt, h₁, h₂, h₃,
    map_one, map_zero, one_mul, zero_mul, add_zero]

/-! ### The decomposition of the target -/

/-- The quadratic form `Ã u² - 2q B_tilde uv + C_tilde v²` of the Hessian coefficients at `(k,
l)`. -/
private noncomputable def hessQ (N : ℕ) (c : ℕ → ℕ → ℝ) (L q : ℝ) (k l : ℕ) : MvPolynomial
    (Fin 4) ℝ :=
  C (hessXX N c L k l) * halfX ^ 2 - C (2 * q * hessXY N c L k l) * (halfX * halfY) +
    C (hessYY N c L k l) * halfY ^ 2

/-- The order-two part `½ ∑ B_{N,k}(A) B_{N,l}(B) (Ã u² - 2q B_tilde uv + C_tilde v²)`. -/
private noncomputable def hessPart (N : ℕ) (c : ℕ → ℕ → ℝ) (a L q : ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
    C 2⁻¹ * hessQ N c L q k l * (bern N k a L midX * bern N l a L midY)

/-- The averaged order-two term of Taylor's formula is `-hessPart`. -/
private theorem hessPart_eq {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0)
    (q : ℝ) :
    C 2⁻¹ * (halfX ^ 2 * (C (L⁻¹ ^ 2) * tensorD 2 0 N c a L midX midY) +
        halfY ^ 2 * (C (L⁻¹ ^ 2) * tensorD 0 2 N c a L midX midY)) +
      C q * (C 2⁻¹ * (2 * (halfX * halfY) * (C (L⁻¹ ^ 2) * tensorD 1 1 N c a L midX midY))) =
      -hessPart N c a L q := by
  have hL2 : ∀ x : MvPolynomial (Fin 4) ℝ, C (L⁻¹ ^ 2) * (C (L ^ 2) * x) = x := by
    intro x
    rw [← mul_assoc, ← map_mul, show L⁻¹ ^ 2 * L ^ 2 = 1 by field_simp, map_one, one_mul]
  rw [tensorD_two_zero hN c hL, tensorD_zero_two hN c hL, tensorD_one_one (by omega) c hL]
  simp only [MvPolynomial.algebraMap_eq, mul_neg, hL2, hessPart, hessQ, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  simp only [map_mul, map_ofNat]
  ring

/-- Taylor's formula at the four corners, averaged. -/
private theorem sum_corners {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0)
    (q : ℝ) :
    ∑ s, ∑ s', C (wt q s s') * tensor N N c a L (X (if s then 1 else 0)) (X (if s' then 3 else 2)) =
      tensor N N c a L midX midY - hessPart N c a L q +
        ∑ s, ∑ s', C (wt q s s') * (C 6⁻¹ * rem N c a L (dirX s) (dirY s')) := by
  set T : ℕ → ℕ → MvPolynomial (Fin 4) ℝ := fun i j ↦ tensorD i j N c a L midX midY with hT
  have h : ∀ s s', tensor N N c a L (X (if s then 1 else 0)) (X (if s' then 3 else 2)) =
      tensor N N c a L midX midY +
        C 2⁻¹ * (halfX ^ 2 * (C (L⁻¹ ^ 2) * T 2 0) + halfY ^ 2 * (C (L⁻¹ ^ 2) * T 0 2)) +
      C (Cube.sgn s) * (C (L⁻¹ ^ 1) * halfX * T 1 0 +
        C 6⁻¹ * (C (L⁻¹ ^ 3) * (halfX ^ 3 * T 3 0 + 3 * halfX * halfY ^ 2 * T 1 2))) +
      C (Cube.sgn s') * (C (L⁻¹ ^ 1) * halfY * T 0 1 +
        C 6⁻¹ * (C (L⁻¹ ^ 3) * (halfY ^ 3 * T 0 3 + 3 * halfX ^ 2 * halfY * T 2 1))) +
      C (Cube.sgn s) * C (Cube.sgn s') *
        (C 2⁻¹ * (2 * (halfX * halfY) * (C (L⁻¹ ^ 2) * T 1 1))) +
      C 6⁻¹ * rem N c a L (dirX s) (dirY s') := by
    intro s s'
    have hc := dval_corner (sgn_eq s) (sgn_eq s') L T halfX halfY
    rw [← dirX_eq, ← dirY_eq] at hc
    rw [X_eq_midX_add_dirX, X_eq_midY_add_dirY, tensor_add_eq]
    linear_combination hc
  simp only [h]
  rw [sum_C_wt_mul q _ _ _ _ fun s s' ↦ C 6⁻¹ * rem N c a L (dirX s) (dirY s'), add_assoc
    (tensor N N c a L midX midY), hT, hessPart_eq hN c a hL q, ← sub_eq_add_neg]

/-- The target is the order-two part plus the averaged remainder part. -/
private theorem oneBitTarget_eq {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0)
    (q Cst : ℝ) :
    oneBitTarget N c a L q Cst = hessPart N c a L q +
      ∑ s, ∑ s', C (wt q s s') * (C Cst * (halfX ^ 4 + halfY ^ 4) -
        C 6⁻¹ * rem N c a L (dirX s) (dirY s')) := by
  rw [show oneBitTarget N c a L q Cst = tensor N N c a L midX midY +
      C Cst * (halfX ^ 4 + halfY ^ 4) - ∑ s, ∑ s', C (wt q s s') *
        tensor N N c a L (X (if s then 1 else 0)) (X (if s' then 3 else 2)) from rfl,
    sum_corners hN c a hL q]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, sum_wt, map_one,
    one_mul]
  ring

/-! ### The remainder -/

/-- The weighted integral `𝒥((1 - z)³ B_{N-j,k}(A + z d) B_{N-4+j,l}(B + z e))`. -/
private noncomputable def ibb (N : ℕ) (a L : ℝ) (j k l : ℕ) (d e : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  Beta.integral ((1 - Polynomial.X) ^ 3 *
    (bern (N - j) k a L (line midX d) * bern (N - (4 - j)) l a L (line midY e)))

/-- The quartic `j u⁴ + (4 - j) v⁴`. -/
private noncomputable def quartic (j : ℕ) : MvPolynomial (Fin 4) ℝ :=
  C (j : ℝ) * halfX ^ 4 + C (4 - j : ℝ) * halfY ^ 4

/-- The monomial `uʲ v⁴⁻ʲ`. -/
private noncomputable def mono (j : ℕ) : MvPolynomial (Fin 4) ℝ := halfX ^ j * halfY ^ (4 - j)

/-- The coefficient `(-1)^{js + (4-j)s'} L⁻⁴ (N)ⱼ (N)₄₋ⱼ Δ_x^j Δ_y^{4-j} c` of the remainder. -/
private noncomputable def gam (N : ℕ) (c : ℕ → ℕ → ℝ) (L : ℝ) (j k l : ℕ) (σ σ' : ℝ) : ℝ :=
  σ ^ j * σ' ^ (4 - j) * (L⁻¹ ^ 4 * ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) *
    (fdx^[j] (fdy^[4 - j] c)) k l)

private theorem integral_mul_C_mul_algebraMap (κ : MvPolynomial (Fin 4) ℝ) (r r' : ℝ)
    (x : Polynomial (MvPolynomial (Fin 4) ℝ)) :
    Beta.integral ((1 - Polynomial.X) ^ 3 * (Polynomial.C κ *
      (algebraMap ℝ _ r * (algebraMap ℝ _ r' * x)))) =
      κ * C r * C r' * Beta.integral ((1 - Polynomial.X) ^ 3 * x) := by
  rw [show (1 - Polynomial.X) ^ 3 * (Polynomial.C κ * (algebraMap ℝ _ r * (algebraMap ℝ _ r' * x)))
      = Polynomial.C (κ * C r * C r') * ((1 - Polynomial.X) ^ 3 * x) by
    simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Polynomial.C_mul]
    ring, Beta.integral_C_mul]

/-- The remainder in the Bernstein bases of degree `(N - j, N - 4 + j)`. -/
private theorem rem_eq (N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) (d e : MvPolynomial (Fin 4) ℝ) :
    rem N c a L d e = ∑ j ∈ range 5, ∑ k ∈ range (N - j + 1), ∑ l ∈ range (N - (4 - j) + 1),
      (Nat.choose 4 j : MvPolynomial (Fin 4) ℝ) * C (L⁻¹ ^ 4) * d ^ j * e ^ (4 - j) *
        C ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) *
        C ((fdx^[j] (fdy^[4 - j] c)) k l) * ibb N a L j k l d e := by
  rw [rem, iterate_derivative_tensor_line, Finset.mul_sum, Beta.integral_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [tensorD_eq, tensor]
  simp only [Finset.mul_sum, Beta.integral_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [integral_mul_C_mul_algebraMap, ibb, MvPolynomial.algebraMap_eq]

private theorem integral_one_sub_X_pow_three :
    Beta.integral ((1 - Polynomial.X) ^ 3 : Polynomial (MvPolynomial (Fin 4) ℝ)) = C (1 / 4) := by
  have h := Beta.integral_X_pow_mul_one_sub_X_pow (R := MvPolynomial (Fin 4) ℝ) 0 3
  rw [pow_zero, one_mul, MvPolynomial.algebraMap_eq] at h
  rw [h]
  congr 1
  norm_num [Nat.factorial]

private theorem integral_one_sub_X_pow_three_real :
    Beta.integral ((1 - Polynomial.X) ^ 3 : Polynomial ℝ) = 1 / 4 := by
  have h := Beta.integral_X_pow_mul_one_sub_X_pow (R := ℝ) 0 3
  rw [pow_zero, one_mul] at h
  rw [h]
  norm_num [Nat.factorial]

/-- The weighted integrals sum to `𝒥((1 - z)³) = 1/4`. -/
private theorem sum_ibb (N : ℕ) (a L : ℝ) (j : ℕ) (d e : MvPolynomial (Fin 4) ℝ) :
    ∑ k ∈ range (N - j + 1), ∑ l ∈ range (N - (4 - j) + 1), ibb N a L j k l d e = C (1 / 4) := by
  have h : ∑ k ∈ range (N - j + 1), ∑ l ∈ range (N - (4 - j) + 1), ibb N a L j k l d e =
      Beta.integral ((1 - Polynomial.X) ^ 3 *
        ((∑ k ∈ range (N - j + 1), bern (N - j) k a L (line midX d)) *
          ∑ l ∈ range (N - (4 - j) + 1), bern (N - (4 - j)) l a L (line midY e))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Beta.integral_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Beta.integral_sum]
    rfl
  rw [h, sum_bern, sum_bern, mul_one, mul_one, integral_one_sub_X_pow_three]

/-- `∑ⱼ C(4, j) Mⱼ (j u⁴ + (4 - j) v⁴)/96 = C (u⁴ + v⁴)`. -/
private theorem sum_quartic {M : ℕ → ℝ} (hM0 : M 0 = M 4) (hM1 : M 1 = M 3) :
    ∑ j ∈ range 5, C ((Nat.choose 4 j : ℝ) * 6⁻¹) * (C (M j / 4) * quartic j) * C (1 / 4) =
      C ((M 4 + 4 * M 3 + 3 * M 2) / 24) * (halfX ^ 4 + halfY ^ 4) := by
  have h : ∀ j, C ((Nat.choose 4 j : ℝ) * 6⁻¹) * (C (M j / 4) * quartic j) * C (1 / 4) =
      C ((Nat.choose 4 j : ℝ) * 6⁻¹ * (M j / 4) * j * (1 / 4)) * halfX ^ 4 +
        C ((Nat.choose 4 j : ℝ) * 6⁻¹ * (M j / 4) * (4 - j) * (1 / 4)) * halfY ^ 4 := by
    intro j
    simp only [quartic, map_mul]
    ring
  have e₁ : ∑ j ∈ range 5, (Nat.choose 4 j : ℝ) * 6⁻¹ * (M j / 4) * j * (1 / 4) =
      (M 4 + 4 * M 3 + 3 * M 2) / 24 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num [Nat.choose]
    rw [hM1]
    ring
  have e₂ : ∑ j ∈ range 5, (Nat.choose 4 j : ℝ) * 6⁻¹ * (M j / 4) * (4 - j) * (1 / 4) =
      (M 4 + 4 * M 3 + 3 * M 2) / 24 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num [Nat.choose]
    rw [hM0, hM1]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, e₁, e₂]
  ring

/-- At a corner, `C (u⁴ + v⁴) - 𝒥((1 - z)³ g'''')/6` is a combination of the weighted integrals
with the quartics `Mⱼ (j u⁴ + (4 - j) v⁴)/4 - γ uʲ v⁴⁻ʲ`. -/
private theorem rem_corner_eq (N : ℕ) (c : ℕ → ℕ → ℝ) (a L : ℝ) {M : ℕ → ℝ}
    (hM0 : M 0 = M 4) (hM1 : M 1 = M 3) (s s' : Bool) :
    C ((M 4 + 4 * M 3 + 3 * M 2) / 24) * (halfX ^ 4 + halfY ^ 4) -
        C 6⁻¹ * rem N c a L (dirX s) (dirY s') =
      ∑ j ∈ range 5, ∑ k ∈ range (N - j + 1), ∑ l ∈ range (N - (4 - j) + 1),
        C ((Nat.choose 4 j : ℝ) * 6⁻¹) * ((C (M j / 4) * quartic j -
          C (gam N c L j k l (Cube.sgn s) (Cube.sgn s')) * mono j) *
            ibb N a L j k l (dirX s) (dirY s')) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← sum_quartic hM0 hM1]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_ibb N a L j (dirX s) (dirY s'), Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    ring
  · rw [rem_eq, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    generalize ibb N a L j k l (dirX s) (dirY s') = I
    rw [dirX_eq, dirY_eq]
    simp only [gam, mono, map_mul, map_pow, map_natCast, mul_pow]
    ring

/-! ### Sums of squares, norms, and degrees -/

private theorem coeffNorm1_halfX_le : coeffNorm1 halfX ≤ 1 := by
  rw [halfX, coeffNorm1_C_mul]
  have := coeffNorm1_sub_le (X 0 : MvPolynomial (Fin 4) ℝ) (X 1)
  rw [coeffNorm1_X, coeffNorm1_X] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private theorem coeffNorm1_halfY_le : coeffNorm1 halfY ≤ 1 := by
  rw [halfY, coeffNorm1_C_mul]
  have := coeffNorm1_sub_le (X 2 : MvPolynomial (Fin 4) ℝ) (X 3)
  rw [coeffNorm1_X, coeffNorm1_X] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private theorem totalDegree_halfX_le : halfX.totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le_of_le (totalDegree_X _).le
    (totalDegree_X _).le).trans (by simp))

private theorem totalDegree_halfY_le : halfY.totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le_of_le (totalDegree_X _).le
    (totalDegree_X _).le).trans (by simp))

/-- `j u⁴ + (4 - j) v⁴ ± 4 uʲ v⁴⁻ʲ` are sums of squares. -/
private theorem isSumSq_quartic {j : ℕ} (hj : j ≤ 4) :
    IsSumSq (quartic j - 4 * mono j) ∧ IsSumSq (quartic j + 4 * mono j) := by
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals refine ⟨?_, ?_⟩ <;>
    simp only [quartic, mono, map_sub, map_ofNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      map_zero, map_one, Nat.reduceSub]
  · convert IsSumSq.zero using 1
    ring
  · convert (IsSumSq.sq (2 * halfY ^ 2)).add (IsSumSq.sq (2 * halfY ^ 2)) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)).add
      ((IsSumSq.sq (halfY ^ 2 - halfX * halfY)).add
        (IsSumSq.sq (halfY ^ 2 - halfX * halfY))) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)).add
      ((IsSumSq.sq (halfY ^ 2 + halfX * halfY)).add
        (IsSumSq.sq (halfY ^ 2 + halfX * halfY))) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)).add (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 + halfY ^ 2)).add (IsSumSq.sq (halfX ^ 2 + halfY ^ 2)) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)).add
      ((IsSumSq.sq (halfX ^ 2 - halfX * halfY)).add
        (IsSumSq.sq (halfX ^ 2 - halfX * halfY))) using 1
    ring
  · convert (IsSumSq.sq (halfX ^ 2 - halfY ^ 2)).add
      ((IsSumSq.sq (halfX ^ 2 + halfX * halfY)).add
        (IsSumSq.sq (halfX ^ 2 + halfX * halfY))) using 1
    ring
  · convert IsSumSq.zero using 1
    ring
  · convert (IsSumSq.sq (2 * halfX ^ 2)).add (IsSumSq.sq (2 * halfX ^ 2)) using 1
    ring

/-- For `|γ| ≤ M`, `M (j u⁴ + (4 - j) v⁴)/4 - γ uʲ v⁴⁻ʲ` is a sum of squares. -/
private theorem isSumSq_quartic_sub {j : ℕ} (hj : j ≤ 4) {M γ : ℝ} (hγ : |γ| ≤ M) :
    IsSumSq (C (M / 4) * quartic j - C γ * mono j) := by
  obtain ⟨h₁, h₂⟩ := isSumSq_quartic hj
  have a₁ : (C (M / 4) : MvPolynomial (Fin 4) ℝ) = C ((M + γ) / 8) + C ((M - γ) / 8) := by
    rw [← map_add]
    congr 1
    ring
  have a₂ : (C γ : MvPolynomial (Fin 4) ℝ) = C 4 * C ((M + γ) / 8) - C 4 * C ((M - γ) / 8) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    ring
  simp only [map_ofNat] at a₂
  rw [show C (M / 4) * quartic j - C γ * mono j = C ((M + γ) / 8) * (quartic j - 4 * mono j) +
      C ((M - γ) / 8) * (quartic j + 4 * mono j) by rw [a₁, a₂]; ring]
  have := abs_le.1 hγ
  exact (isSumSq_C_mul (by linarith) h₁).add (isSumSq_C_mul (by linarith) h₂)

private theorem coeffNorm1_quartic_sub_le {j : ℕ} (hj : j ≤ 4) {M γ : ℝ} (hγ : |γ| ≤ M) :
    coeffNorm1 (C (M / 4) * quartic j - C γ * mono j) ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg γ).trans hγ
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hu := coeffNorm1_pow_le_of_le coeffNorm1_halfX_le
  have hv := coeffNorm1_pow_le_of_le coeffNorm1_halfY_le
  simp only [one_pow] at hu hv
  have hq : coeffNorm1 (quartic j) ≤ 4 := by
    refine (coeffNorm1_add_le _ _).trans ?_
    rw [coeffNorm1_C_mul, coeffNorm1_C_mul, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_nonneg (by linarith)]
    nlinarith [hu 4, hv 4, coeffNorm1_nonneg (halfX ^ 4), coeffNorm1_nonneg (halfY ^ 4)]
  have hm : coeffNorm1 (mono j) ≤ 1 := by
    simpa [mono] using coeffNorm1_mul_le_of_le (hu j) (hv (4 - j))
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_C_mul, coeffNorm1_C_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg γ, coeffNorm1_nonneg (quartic j), coeffNorm1_nonneg (mono j)]

private theorem totalDegree_quartic_sub_le {j : ℕ} (hj : j ≤ 4) (M γ : ℝ) :
    (C (M / 4) * quartic j - C γ * mono j).totalDegree ≤ 4 := by
  have hu := fun n ↦ totalDegree_pow_le_of_le n totalDegree_halfX_le
  have hv := fun n ↦ totalDegree_pow_le_of_le n totalDegree_halfY_le
  have h₁ : (C (M / 4) * quartic j).totalDegree ≤ 4 :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_add_le_of_le
      ((totalDegree_C_mul_le _ _).trans (hu 4)) ((totalDegree_C_mul_le _ _).trans (hv 4))).trans
        (by simp))
  have h₂ : (C γ * mono j).totalDegree ≤ 4 :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_mul_le_of_le (hu j) (hv (4 - j))).trans
      (by omega))
  exact (totalDegree_sub_le_of_le h₁ h₂).trans (by simp)

/-- `α u² - 2β uv + γ v² = α (u - (β/α) v)² + (γ - β²/α) v²` is a sum of squares for `α > 0`
and `β² ≤ α γ`. -/
private theorem isSumSq_quadratic {α β γ : ℝ} (hα : 0 < α) (hβ : β ^ 2 ≤ α * γ)
    (u v : MvPolynomial (Fin 4) ℝ) :
    IsSumSq (C α * u ^ 2 - C (2 * β) * (u * v) + C γ * v ^ 2) := by
  have e₁ : (C (2 * β) : MvPolynomial (Fin 4) ℝ) = 2 * (C α * C (β / α)) := by
    rw [← map_mul, show α * (β / α) = β by field_simp, map_mul, map_ofNat]
  have e₂ : (C (γ - β ^ 2 / α) : MvPolynomial (Fin 4) ℝ) = C γ - C α * C (β / α) ^ 2 := by
    rw [← map_pow, ← map_mul, ← map_sub]
    congr 1
    field_simp
  rw [show C α * u ^ 2 - C (2 * β) * (u * v) + C γ * v ^ 2 =
      C α * (u - C (β / α) * v) ^ 2 + C (γ - β ^ 2 / α) * v ^ 2 by rw [e₁, e₂]; ring]
  have : β ^ 2 / α ≤ γ := by rw [div_le_iff₀ hα]; linarith
  exact (isSumSq_C_mul hα.le (IsSumSq.sq _)).add (isSumSq_C_mul (by linarith) (IsSumSq.sq _))

private theorem isSumSq_hessQ {N : ℕ} {c : ℕ → ℕ → ℝ} {L q : ℝ} {k l : ℕ}
    (hA : 0 < hessXX N c L k l)
    (hB : q ^ 2 * hessXY N c L k l ^ 2 ≤ hessXX N c L k l * hessYY N c L k l) :
    IsSumSq (C 2⁻¹ * hessQ N c L q k l) := by
  refine isSumSq_C_mul (by norm_num) ?_
  rw [hessQ, show 2 * q * hessXY N c L k l = 2 * (q * hessXY N c L k l) by ring]
  exact isSumSq_quadratic hA (by rw [mul_pow]; exact hB) _ _

private theorem totalDegree_hessQ_le (N : ℕ) (c : ℕ → ℕ → ℝ) (L q : ℝ) (k l : ℕ) :
    (C 2⁻¹ * hessQ N c L q k l).totalDegree ≤ 2 := by
  have hu := totalDegree_pow_le_of_le 2 totalDegree_halfX_le
  have hv := totalDegree_pow_le_of_le 2 totalDegree_halfY_le
  have huv := totalDegree_mul_le_of_le totalDegree_halfX_le totalDegree_halfY_le
  refine (totalDegree_C_mul_le _ _).trans ((totalDegree_add_le_of_le
    (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans hu)
      ((totalDegree_C_mul_le _ _).trans huv)) ((totalDegree_C_mul_le _ _).trans hv)).trans ?_)
  simp

private theorem coeffNorm1_hessQ_le {N : ℕ} {c : ℕ → ℕ → ℝ} {L q : ℝ} {k l : ℕ}
    (hA : 0 < hessXX N c L k l) (hC : 0 < hessYY N c L k l)
    (hB : q ^ 2 * hessXY N c L k l ^ 2 ≤ hessXX N c L k l * hessYY N c L k l) :
    coeffNorm1 (C 2⁻¹ * hessQ N c L q k l) ≤ hessXX N c L k l + hessYY N c L k l := by
  set α := hessXX N c L k l
  set β := hessXY N c L k l
  set γ := hessYY N c L k l
  have hβ : |2 * q * β| ≤ α + γ := by
    refine (sq_le_sq₀ (abs_nonneg _) (by linarith)).1 ?_
    rw [sq_abs]
    nlinarith [sq_nonneg (α - γ)]
  have hu := coeffNorm1_pow_le_of_le coeffNorm1_halfX_le 2
  have hv := coeffNorm1_pow_le_of_le coeffNorm1_halfY_le 2
  have huv := coeffNorm1_mul_le_of_le coeffNorm1_halfX_le coeffNorm1_halfY_le
  rw [one_pow] at hu hv
  rw [one_mul] at huv
  rw [coeffNorm1_C_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hessQ]
  have h := coeffNorm1_add_le_of_le (coeffNorm1_sub_le_of_le
    (le_of_eq (coeffNorm1_C_mul α (halfX ^ 2))) (le_of_eq (coeffNorm1_C_mul (2 * q * β)
      (halfX * halfY)))) (le_of_eq (coeffNorm1_C_mul γ (halfY ^ 2)))
  rw [abs_of_pos hA, abs_of_pos hC] at h
  nlinarith [abs_nonneg (2 * q * β), coeffNorm1_nonneg (halfX ^ 2),
    coeffNorm1_nonneg (halfX * halfY), coeffNorm1_nonneg (halfY ^ 2)]

/-- `C(N - 2, k) + 2 C(N - 2, k - 1) + C(N - 2, k - 2) ≤ C(N, k)` (an equality). -/
private theorem sum_choose_mul_choose_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∑ e ∈ (range 3).filter (· ≤ k), (N - 2).choose (k - e) * (2 : ℕ).choose e ≤ N.choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rcases k with _ | _ | m
  · simp
  · simp [Finset.sum_filter, Finset.sum_range_succ, Nat.choose_succ_succ]
    omega
  · simp [Finset.sum_filter, Finset.sum_range_succ, Nat.choose_succ_succ]
    omega

/-- Minus an average of values `f m` with `-f m ≤ 4` (for `m + 2 ≤ N`) is at most `4`. -/
private theorem neg_sum_le {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) {f : ℕ → ℝ}
    (hf : ∀ m, m + 2 ≤ N → -f m ≤ 4) :
    -∑ e ∈ (range 3).filter (· ≤ k),
      ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * f (k - e) ≤ 4 := by
  have hNk : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have hterm : ∀ e ∈ (range 3).filter (· ≤ k),
      -(((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) * f (k - e)) ≤
        4 * ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) := by
    intro e _
    by_cases h : k - e + 2 ≤ N
    · have := hf (k - e) h
      have : (0 : ℝ) ≤ ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) := by
        positivity
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - 2 < k - e)]
      simp
  have hsum : ∑ e ∈ (range 3).filter (· ≤ k),
      ((N - 2).choose (k - e) * (2 : ℕ).choose e / N.choose k : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hNk]
    exact_mod_cast sum_choose_mul_choose_le hN k
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  linarith

private theorem neg_mul_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 0 < L) {S : ℝ} (hS : -S ≤ 4) :
    -((N : ℝ) * (N - 1) / L ^ 2) * S ≤ 4 * N ^ 2 / L ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hK : 0 ≤ (N : ℝ) * (N - 1) / L ^ 2 := by
    have : (0 : ℝ) ≤ N - 1 := by linarith
    positivity
  rw [neg_mul, ← mul_neg]
  calc (N : ℝ) * (N - 1) / L ^ 2 * -S ≤ (N : ℝ) * (N - 1) / L ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hS hK
    _ ≤ 4 * N ^ 2 / L ^ 2 := by
        rw [div_mul_eq_mul_div, mul_comm _ (4 : ℝ)]
        gcongr
        nlinarith

private theorem hessXX_le {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℕ → ℝ}
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ 2) {L : ℝ} (hL : 0 < L) {k l : ℕ} (hk : k ≤ N)
    (hl : l ≤ N) : hessXX N c L k l ≤ 4 * N ^ 2 / L ^ 2 := by
  have hS := neg_sum_le hN hk (f := fun m ↦ (fdx^[2] c) m l) fun m hm ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fdx]
    have h₀ := hc m (by omega) l hl
    have h₁ := hc (m + 1) (by omega) l hl
    have h₂ := hc (m + 1 + 1) (by omega) l hl
    linarith
  exact neg_mul_le hN hL hS

private theorem hessYY_le {N : ℕ} (hN : 2 ≤ N) {c : ℕ → ℕ → ℝ}
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ 2) {L : ℝ} (hL : 0 < L) {k l : ℕ} (hk : k ≤ N)
    (hl : l ≤ N) : hessYY N c L k l ≤ 4 * N ^ 2 / L ^ 2 := by
  have hS := neg_sum_le hN hl (f := fun m ↦ (fdy^[2] c) k m) fun m hm ↦ by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fdy]
    have h₀ := hc k hk m (by omega)
    have h₁ := hc k hk (m + 1) (by omega)
    have h₂ := hc k hk (m + 1 + 1) (by omega)
    linarith
  exact neg_mul_le hN hL hS

/-! ### Certificates -/

section Certificates

variable {a L : ℝ}

private theorem derives_X_sub (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (i : Fin 4) :
    Derives (endpointBox a (a + L)) 1 1 (2 + L) (X i - C a) := by
  have hmem : X i - C a ∈ (endpointBox a (a + L)).ineq :=
    Set.mem_union_left _ (Set.mem_range_self i)
  have hdeg : (X i - C a : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_C a).le).trans (by simp)
  refine (Derives.of_mem hmem hdeg).mono_size ?_
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_X, coeffNorm1_C, abs_of_nonneg ha0]
  linarith

private theorem derives_C_sub (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (i : Fin 4) :
    Derives (endpointBox a (a + L)) 1 1 (2 + L) (C (a + L) - X i) := by
  have hmem : C (a + L) - X i ∈ (endpointBox a (a + L)).ineq :=
    Set.mem_union_right _ (Set.mem_range_self i)
  have hdeg : (C (a + L) - X i : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub_le_of_le (totalDegree_C (a + L)).le (totalDegree_X i).le).trans (by simp)
  refine (Derives.of_mem hmem hdeg).mono_size ?_
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_X, coeffNorm1_C, abs_of_nonneg (by linarith)]
  linarith

/-- The Bernstein basis polynomials at the midpoint, from the endpoint constraints. -/
private theorem derives_bern_mid (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) {i i' : Fin 4} {N k : ℕ}
    (hk : k ≤ N) : Derives (endpointBox a (a + L)) N 2 (N.choose k * ((2 + L) / L) ^ N)
      (bern N k a L (C (1 / 2) * (X i + X i'))) := by
  have h₁ : Derives (endpointBox a (a + L)) 1 1 (2 + L) (C (1 / 2) * (X i + X i') - C a) := by
    refine ((((derives_X_sub ha0 ha1 hL i).C_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      ((derives_X_sub ha0 ha1 hL i').C_mul (by norm_num : (0 : ℝ) ≤ 1 / 2))).mono_size
        (by linarith)).congr ?_
    linear_combination (-C a : MvPolynomial (Fin 4) ℝ) * C_half_mul_two
  have h₂ : Derives (endpointBox a (a + L)) 1 1 (2 + L)
      (C (a + L) - C (1 / 2) * (X i + X i')) := by
    refine ((((derives_C_sub ha0 ha1 hL i).C_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      ((derives_C_sub ha0 ha1 hL i').C_mul (by norm_num : (0 : ℝ) ≤ 1 / 2))).mono_size
        (by linarith)).congr ?_
    linear_combination (C (a + L) : MvPolynomial (Fin 4) ℝ) * C_half_mul_two
  have h := Derives.bern hL h₁ h₂ hk
  rwa [mul_one, mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk] at h

/-- `∑_{k ≤ m} ∑_{l ≤ m'} C(m, k) C(m', l) Z = 2^{m + m'} Z`. -/
private theorem sum_choose_mul_choose (m m' : ℕ) (Z : ℝ) :
    ∑ k ∈ range (m + 1), ∑ l ∈ range (m' + 1), (m.choose k : ℝ) * m'.choose l * Z =
      2 ^ (m + m') * Z := by
  have h : ∀ n, ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := fun n ↦ by
    exact_mod_cast Nat.sum_range_choose n
  rw [show ∑ k ∈ range (m + 1), ∑ l ∈ range (m' + 1), (m.choose k : ℝ) * m'.choose l * Z =
      (∑ k ∈ range (m + 1), (m.choose k : ℝ)) * (∑ l ∈ range (m' + 1), (m'.choose l : ℝ)) * Z by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul], h, h, pow_add]

variable {N : ℕ} {c : ℕ → ℕ → ℝ} {q : ℝ}

/-- The order-two part is proved from the endpoint constraints. -/
private theorem derives_hessPart (hN : 2 ≤ N) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L)
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ 2)
    (hXX : ∀ k ≤ N, ∀ l ≤ N, 0 < hessXX N c L k l)
    (hYY : ∀ k ≤ N, ∀ l ≤ N, 0 < hessYY N c L k l)
    (hXY : ∀ k ≤ N, ∀ l ≤ N, q ^ 2 * hessXY N c L k l ^ 2 ≤ hessXX N c L k l * hessYY N c L k l) :
    Derives (endpointBox a (a + L)) (2 * N + 2) 8 (8 * N ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N))
      (hessPart N c a L q) := by
  have hterm : ∀ k ∈ range (N + 1), ∀ l ∈ range (N + 1), Derives (endpointBox a (a + L))
      (2 * N + 2) 8 ((N.choose k : ℝ) * N.choose l * (8 * N ^ 2 / L ^ 2 * ((2 + L) / L) ^ (2 * N)))
      (C 2⁻¹ * hessQ N c L q k l * (bern N k a L midX * bern N l a L midY)) := by
    intro k hk l hl
    have hk : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hl : l ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have h := ((derives_bern_mid ha0 ha1 hL (i := 0) (i' := 1) hk).mul
      (derives_bern_mid ha0 ha1 hL (i := 2) (i' := 3) hl)).mul_left
        (isSumSq_hessQ (q := q) (hXX k hk l hl) (hXY k hk l hl))
    have hdeg := totalDegree_hessQ_le N c L q k l
    have hnorm := (coeffNorm1_hessQ_le (q := q) (hXX k hk l hl) (hYY k hk l hl)
      (hXY k hk l hl)).trans (add_le_add (hessXX_le hN hc hL hk hl) (hessYY_le hN hc hL hk hl))
    refine ((h.mono_degree (by omega)).mono_width (by norm_num)).mono_size ?_
    calc coeffNorm1 (C 2⁻¹ * hessQ N c L q k l) *
          (N.choose k * ((2 + L) / L) ^ N * (N.choose l * ((2 + L) / L) ^ N)) ≤
        (4 * N ^ 2 / L ^ 2 + 4 * N ^ 2 / L ^ 2) *
          (N.choose k * ((2 + L) / L) ^ N * (N.choose l * ((2 + L) / L) ^ N)) := by
          gcongr
      _ = _ := by ring
  refine (Derives.sum _ fun k hk ↦ Derives.sum _ (hterm k hk)).mono_size (le_of_eq ?_)
  rw [sum_choose_mul_choose, ← mul_assoc, mul_comm _ (8 * (N : ℝ) ^ 2 / L ^ 2), mul_assoc,
    ← two_mul, ← mul_pow]
  congr 2
  field_simp
  ring

private theorem wt_nonneg (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s s' : Bool) : 0 ≤ wt q s s' := by
  cases s <;> cases s' <;> simp only [wt, Cube.sgn] <;> norm_num <;> linarith

private theorem eval_one_sub_X_pow_three_nonneg :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ((1 - Polynomial.X) ^ 3 : Polynomial ℝ).eval z := by
  intro z hz
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  exact pow_nonneg (by linarith [hz.2]) 3

/-- The weighted integrals are proved from the endpoint constraints. -/
private theorem derives_ibb (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) {j k l : ℕ} (hk : k ≤ N - j)
    (hl : l ≤ N - (4 - j)) (s s' : Bool) :
    Derives (endpointBox a (a + L)) (N - j + (N - (4 - j))) 8
      ((N - j).choose k * (N - (4 - j)).choose l * (1 / 4) *
        ((2 + L) / L) ^ (N - j + (N - (4 - j))))
      (ibb N a L j k l (dirX s) (dirY s')) := by
  have h := Derives.integral_bern_mul_bern hL (derives_X_sub ha0 ha1 hL 0)
    (derives_C_sub ha0 ha1 hL 0) (derives_X_sub ha0 ha1 hL 1) (derives_C_sub ha0 ha1 hL 1)
    (derives_X_sub ha0 ha1 hL 2) (derives_C_sub ha0 ha1 hL 2) (derives_X_sub ha0 ha1 hL 3)
    (derives_C_sub ha0 ha1 hL 3) eval_one_sub_X_pow_three_nonneg (sgn_eq s) (sgn_eq s') hk hl
  rw [integral_one_sub_X_pow_three_real] at h
  refine h.congr ?_
  simp only [ibb, midX, midY, dirX, dirY, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X]

private theorem nonneg_of_abs_fd_le {M : ℕ → ℝ} (hN : 4 ≤ N) (hL : 0 < L)
    (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j) {j : ℕ} (hj : j ≤ 4) : 0 ≤ M j := by
  have h := (abs_nonneg _).trans (hM j hj 0 0 (by omega) (by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

/-- `|γ| ≤ Mⱼ`, from the bounds on the fourth differences and `(N)ⱼ (N)₄₋ⱼ ≤ N⁴`. -/
private theorem abs_gam_le {M : ℕ → ℝ} (hN : 4 ≤ N) (hL : 0 < L)
    (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j) {j k l : ℕ} (hj : j ≤ 4)
    (hk : k + j ≤ N) (hl : l + (4 - j) ≤ N) (s s' : Bool) :
    |gam N c L j k l (Cube.sgn s) (Cube.sgn s')| ≤ M j := by
  have habs : ∀ b, |Cube.sgn b| = 1 := fun b ↦ by cases b <;> simp [Cube.sgn]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd : ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 := by
    have := Nat.mul_le_mul (Nat.descFactorial_le_pow N j) (Nat.descFactorial_le_pow N (4 - j))
    rw [← pow_add, show j + (4 - j) = 4 by omega] at this
    exact_mod_cast this
  have hMj := nonneg_of_abs_fd_le hN hL hM hj
  simp only [gam, abs_mul, abs_pow, habs, one_pow, one_mul,
    abs_of_pos (pow_pos (inv_pos.2 hL) 4), Nat.abs_cast]
  calc L⁻¹ ^ 4 * ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) *
        |(fdx^[j] (fdy^[4 - j] c)) k l| ≤
      L⁻¹ ^ 4 * ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) *
        ((L / N) ^ 4 * M j) := by
        gcongr
        exact hM j hj k l hk hl
    _ = ((N.descFactorial j * N.descFactorial (4 - j) : ℕ) : ℝ) / N ^ 4 * M j := by
        field_simp
    _ ≤ M j := mul_le_of_le_one_left hMj (div_le_one_of_le₀ hd (by positivity))

/-- A term of the remainder part, from the weighted integral times a sum of squares. -/
private theorem derives_rem_term {M : ℕ → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hN : 4 ≤ N)
    (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j) {j k l : ℕ} (hj : j ≤ 4)
    (hk : k ≤ N - j) (hl : l ≤ N - (4 - j)) (s s' : Bool) :
    Derives (endpointBox a (a + L)) (2 * N + 2) 8
      ((N - j).choose k * (N - (4 - j)).choose l *
        ((Nat.choose 4 j : ℝ) * 6⁻¹ * (2 * M j) * (1 / 4) * ((2 + L) / L) ^ (2 * N - 4)))
      (C ((Nat.choose 4 j : ℝ) * 6⁻¹) * ((C (M j / 4) * quartic j -
        C (gam N c L j k l (Cube.sgn s) (Cube.sgn s')) * mono j) *
          ibb N a L j k l (dirX s) (dirY s'))) := by
  have hγ := abs_gam_le (k := k) (l := l) hN hL hM hj (by omega) (by omega) s s'
  have h := ((derives_ibb ha0 ha1 hL hk hl s s').mul_left (isSumSq_quartic_sub hj hγ)).C_mul
    (by positivity : (0 : ℝ) ≤ (Nat.choose 4 j : ℝ) * 6⁻¹)
  have hdeg := totalDegree_quartic_sub_le hj (M j) (gam N c L j k l (Cube.sgn s) (Cube.sgn s'))
  have hnorm := coeffNorm1_quartic_sub_le hj hγ
  rw [show N - j + (N - (4 - j)) = 2 * N - 4 by omega] at h
  refine (h.mono_degree (by omega)).mono_size ?_
  have hX : 0 < (2 + L) / L := div_pos (by linarith) hL
  have hZ : (0 : ℝ) ≤ (N - j).choose k * (N - (4 - j)).choose l * (1 / 4) *
      ((2 + L) / L) ^ (2 * N - 4) := mul_nonneg (by positivity) (pow_nonneg hX.le _)
  calc _ ≤ (Nat.choose 4 j : ℝ) * 6⁻¹ * (2 * M j * ((N - j).choose k * (N - (4 - j)).choose l *
        (1 / 4) * ((2 + L) / L) ^ (2 * N - 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm hZ) (by positivity)
    _ = _ := by ring

/-- At a corner, the remainder part is proved from the endpoint constraints. -/
private theorem derives_rem_corner {M : ℕ → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hN : 4 ≤ N)
    (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j)
    (hM0 : M 0 = M 4) (hM1 : M 1 = M 3) (s s' : Bool) :
    Derives (endpointBox a (a + L)) (2 * N + 2) 8
      (4 * ((M 4 + 4 * M 3 + 3 * M 2) / 24) * (4 / L + 2) ^ (2 * N - 4))
      (C ((M 4 + 4 * M 3 + 3 * M 2) / 24) * (halfX ^ 4 + halfY ^ 4) -
        C 6⁻¹ * rem N c a L (dirX s) (dirY s')) := by
  rw [rem_corner_eq N c a L hM0 hM1 s s']
  refine (Derives.sum _ fun j hj ↦ Derives.sum _ fun k hk ↦ Derives.sum _ fun l hl ↦
    derives_rem_term ha0 ha1 hL hN hM (Nat.lt_succ_iff.1 (mem_range.1 hj))
      (Nat.lt_succ_iff.1 (mem_range.1 hk)) (Nat.lt_succ_iff.1 (mem_range.1 hl)) s s').mono_size
        (le_of_eq ?_)
  have h : ∀ j ∈ range 5, ∑ k ∈ range (N - j + 1), ∑ l ∈ range (N - (4 - j) + 1),
      ((N - j).choose k : ℝ) * (N - (4 - j)).choose l *
        ((Nat.choose 4 j : ℝ) * 6⁻¹ * (2 * M j) * (1 / 4) * ((2 + L) / L) ^ (2 * N - 4)) =
      2 ^ (2 * N - 4) *
        ((Nat.choose 4 j : ℝ) * 6⁻¹ * (2 * M j) * (1 / 4) * ((2 + L) / L) ^ (2 * N - 4)) := by
    intro j hj
    have := mem_range.1 hj
    rw [sum_choose_mul_choose, show N - j + (N - (4 - j)) = 2 * N - 4 by omega]
  rw [sum_congr rfl h, show (4 / L + 2) = 2 * ((2 + L) / L) by field_simp; ring, mul_pow]
  simp only [sum_range_succ, sum_range_zero]
  rw [hM0, hM1]
  norm_num [Nat.choose]
  ring

/-- The averaged remainder part is proved from the endpoint constraints. -/
private theorem derives_rem {M : ℕ → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hN : 4 ≤ N)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j)
    (hM0 : M 0 = M 4) (hM1 : M 1 = M 3) :
    Derives (endpointBox a (a + L)) (2 * N + 2) 8
      (4 * ((M 4 + 4 * M 3 + 3 * M 2) / 24) * (4 / L + 2) ^ (2 * N - 4))
      (∑ s, ∑ s', C (wt q s s') * (C ((M 4 + 4 * M 3 + 3 * M 2) / 24) *
        (halfX ^ 4 + halfY ^ 4) - C 6⁻¹ * rem N c a L (dirX s) (dirY s'))) := by
  refine (Derives.sum _ fun s _ ↦ Derives.sum _ fun s' _ ↦
    (derives_rem_corner ha0 ha1 hL hN hM hM0 hM1 s s').C_mul (wt_nonneg hq0 hq1 s s')).mono_size
      (le_of_eq ?_)
  simp only [← Finset.sum_mul, sum_wt, one_mul]

private theorem size_le {N : ℕ} {L Cst : ℝ} (hN : 4 ≤ N) (hL : 0 < L) (hC : 0 ≤ Cst) :
    8 * N ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N) + 4 * Cst * (4 / L + 2) ^ (2 * N - 4) ≤
      oneBitSize N L Cst := by
  have hX : 1 ≤ 4 / L + 2 := by
    have : 0 < 4 / L := div_pos (by norm_num) hL
    linarith
  have hp : (4 / L + 2) ^ (2 * N - 4) ≤ (4 / L + 2) ^ (2 * N) :=
    pow_le_pow_right₀ hX (by omega)
  have hX0 : 0 ≤ (4 / L + 2) ^ (2 * N) := pow_nonneg (by linarith) _
  have hK : 0 ≤ (N : ℝ) ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N) := mul_nonneg (by positivity) hX0
  have h₁ : 4 * Cst * (4 / L + 2) ^ (2 * N - 4) ≤ 4 * Cst * (4 / L + 2) ^ (2 * N) :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  rw [oneBitSize]
  have e₁ : 8 * (N : ℝ) ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N) =
      8 * ((N : ℝ) ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N)) := by ring
  have e₂ : (16 * (N : ℝ) ^ 2 / L ^ 2 + 4 * Cst) * (4 / L + 2) ^ (2 * N) =
      16 * ((N : ℝ) ^ 2 / L ^ 2 * (4 / L + 2) ^ (2 * N)) + 4 * Cst * (4 / L + 2) ^ (2 * N) := by
    ring
  rw [e₁, e₂]
  linarith

end Certificates

end

end MIS

namespace Derives

open MvPolynomial MIS

/-- **The one-bit inequality** for a tensor Bernstein polynomial whose Hessian at correlation `q`
has negative semidefinite coefficient matrices, with the fourth differences of its grid values
bounded by `(L/N)⁴ Mⱼ`. -/
theorem one_bit {N : ℕ} (hN : 4 ≤ N) {c : ℕ → ℕ → ℝ} {a L q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ 2)
    (hXX : ∀ k ≤ N, ∀ l ≤ N, 0 < hessXX N c L k l)
    (hYY : ∀ k ≤ N, ∀ l ≤ N, 0 < hessYY N c L k l)
    (hXY : ∀ k ≤ N, ∀ l ≤ N, q ^ 2 * hessXY N c L k l ^ 2 ≤ hessXX N c L k l * hessYY N c L k l)
    {M : ℕ → ℝ} (hM : ∀ j ≤ 4, ∀ k l, k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] c)) k l| ≤ (L / N) ^ 4 * M j)
    (hM0 : M 0 = M 4) (hM1 : M 1 = M 3) :
    Derives (endpointBox a (a + L)) (2 * N + 2) 8
      (oneBitSize N L ((M 4 + 4 * M 3 + 3 * M 2) / 24))
      (oneBitTarget N c a L q ((M 4 + 4 * M 3 + 3 * M 2) / 24)) := by
  have hN2 : 2 ≤ N := by omega
  have hC : 0 ≤ (M 4 + 4 * M 3 + 3 * M 2) / 24 := by
    have h₂ := nonneg_of_abs_fd_le hN hL hM (by norm_num : 2 ≤ 4)
    have h₃ := nonneg_of_abs_fd_le hN hL hM (by norm_num : 3 ≤ 4)
    have h₄ := nonneg_of_abs_fd_le hN hL hM (le_refl 4)
    positivity
  rw [oneBitTarget_eq hN2 c a hL.ne' q]
  exact ((derives_hessPart hN2 ha0 ha1 hL hc hXX hYY hXY).add
    (derives_rem ha0 ha1 hL hN hq0 hq1 hM hM0 hM1)).mono_size
      (size_le hN hL hC)

end Derives

end SoS
