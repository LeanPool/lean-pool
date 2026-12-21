/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HPoly
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HeatPoly
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.Gauss
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# NQR Proposition 5.6: the biorthogonal functions of the RBM kernel

NQR Thm. 5.1 uses `Ψ^n_k = ∂^k e^{t∂²/2} δ_{X₀(n−k)}` and functions `Φ^n_k` defined
implicitly by (1) `⟨Ψ^n_k, Φ^n_ℓ⟩ = 1_{k = ℓ}` and (2) `Φ^n_k` is a polynomial of degree at most
`n − 1`. Prop. 5.6: `Φ^n_k = e^{−t∂²/2} h^n_k(0, ·)`. We prove that these polynomials satisfy
(1) and (2), and that (1) and (2) determine them.
-/

@[expose] public section

open MeasureTheory Polynomial

namespace KPZIdentification.RBM.Formula

/-- NQR Thm. 5.1: `Ψ^n_k(x) = ∂_x^k p_t(x − X₀(n − k))`, i.e. `∂^k e^{t∂²/2} δ_{X₀(n−k)}`. -/
noncomputable def rbmPsi (X0 : ℕ → ℝ) (t : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun y => rbmHeat t (y - X0 (n - k))) x

/-- NQR Prop. 5.6: `Φ^n_k = e^{−t∂²/2} h^n_k(0, ·)`, a polynomial (Remark 5.5). -/
noncomputable def rbmPhi (X0 : ℕ → ℝ) (t : ℝ) (n k : ℕ) : ℝ[X] :=
  rbmHeatPoly (-t) (rbmH X0 n k 0)

theorem natDegree_rbmHeatPoly_le (s : ℝ) (p : ℝ[X]) :
    (rbmHeatPoly s p).natDegree ≤ p.natDegree := by
  unfold rbmHeatPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _))

theorem iterate_derivative_rbmHeatPoly (s : ℝ) (k : ℕ) (p : ℝ[X]) :
    derivative^[k] (rbmHeatPoly s p) = rbmHeatPoly s (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_rbmHeatPoly, Function.iterate_succ_apply']

private theorem integrable_rbmHeat_mul_eval {t : ℝ} (ht : 0 < t) (a : ℝ) (p : ℝ[X]) :
    Integrable (fun x => rbmHeat t (x - a) * p.eval x) := by
  simpa only [mul_comm] using integrable_eval_mul_rbmHeat_sub ht a p

/-- The heat kernel integrates `e^{−t∂²/2} r` to `r(a)`: `e^{t∂²/2} e^{−t∂²/2} r = r`. -/
theorem integral_rbmHeat_mul_rbmHeatPoly {t : ℝ} (ht : 0 < t) (a : ℝ) (r : ℝ[X]) :
    ∫ x, rbmHeat t (x - a) * (rbmHeatPoly (-t) r).eval x = r.eval a := by
  set q := r /ₘ (X - C a)
  have hr : r = C (r.eval a) + (X - C a) * q := by
    conv_lhs => rw [← modByMonic_add_div r (X - C a)]
    rw [modByMonic_X_sub_C_eq_C_eval]
  have hB : rbmHeatPoly (-t) r = C (r.eval a) + (X - C a) * rbmHeatPoly (-t) q +
      C (-t) * rbmHeatPoly (-t) (derivative q) := by
    conv_lhs => rw [hr]
    rw [rbmHeatPoly_add, rbmHeatPoly_C, rbmHeatPoly_X_sub_C_mul, add_assoc]
  have hS := integral_rbmHeat_mul_X_sub_C ht a (rbmHeatPoly (-t) q)
  rw [derivative_rbmHeatPoly] at hS
  have i1 := integrable_rbmHeat_mul_eval ht a (C (r.eval a))
  have i2 := integrable_rbmHeat_mul_eval ht a ((X - C a) * rbmHeatPoly (-t) q)
  have i3 := integrable_rbmHeat_mul_eval ht a (C (-t) * rbmHeatPoly (-t) (derivative q))
  rw [hB]
  simp only [eval_add, mul_add]
  rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, hS]
  simp only [eval_C, eval_mul]
  rw [integral_mul_const, integral_rbmHeat_sub ht]
  have e3 : (∫ x, rbmHeat t (x - a) * (-t * (rbmHeatPoly (-t) (derivative q)).eval x)) =
      -t * ∫ x, rbmHeat t (x - a) * (rbmHeatPoly (-t) (derivative q)).eval x := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [e3]
  ring

/-- The pairing of `Ψ^n_k` with a polynomial, after `k` integrations by parts. -/
theorem integral_rbmPsi_mul (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n k : ℕ) (q : ℝ[X]) :
    ∫ x, rbmPsi X0 t n k x * q.eval x =
      (-1) ^ k * ∫ x, rbmHeat t (x - X0 (n - k)) * (derivative^[k] q).eval x :=
  integral_iteratedDeriv_rbmHeat_mul ht _ k q

theorem integrable_rbmPsi_mul (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n k : ℕ) (q : ℝ[X]) :
    Integrable (fun x => rbmPsi X0 t n k x * q.eval x) := by
  unfold rbmPsi
  rw [iteratedDeriv_rbmHeat_sub ht]
  convert integrable_eval_mul_rbmHeat_sub ht (X0 (n - k)) (rbmHeatDerivPoly t (X0 (n - k)) k * q)
    using 1
  ext x
  simp only [eval_mul]
  ring

/-- NQR Prop. 5.6, biorthogonality: `⟨Ψ^n_k, Φ^n_ℓ⟩_{L²(ℝ)} = 1_{k = ℓ}`. -/
theorem integral_rbmPsi_mul_rbmPhi (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n k ℓ : ℕ) :
    ∫ x, rbmPsi X0 t n k x * (rbmPhi X0 t n ℓ).eval x = if k = ℓ then 1 else 0 := by
  rw [integral_rbmPsi_mul X0 ht, rbmPhi, iterate_derivative_rbmHeatPoly,
    integral_rbmHeat_mul_rbmHeatPoly ht, eval_iterate_derivative_rbmH]
  split_ifs with h
  · rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  · rw [mul_zero]

/-- NQR Prop. 5.6, degree: `Φ^n_k` is a polynomial of degree at most `k`. -/
theorem natDegree_rbmPhi_le (X0 : ℕ → ℝ) (t : ℝ) (n k : ℕ) :
    (rbmPhi X0 t n k).natDegree ≤ k :=
  (natDegree_rbmHeatPoly_le _ _).trans ((natDegree_rbmH X0 n k 0).trans (Nat.sub_le _ _))

/-- A polynomial of degree `< n` that is orthogonal to `Ψ^n_0, …, Ψ^n_{n−1}` vanishes. -/
theorem eq_zero_of_integral_rbmPsi_mul (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} {D : ℝ[X]}
    (hdeg : D.natDegree < n) (horth : ∀ k < n, ∫ x, rbmPsi X0 t n k x * D.eval x = 0) :
    D = 0 := by
  have key : ∀ j, j ≤ n → derivative^[n - j] D = 0 := by
    intro j
    induction j with
    | zero => intro _; exact iterate_derivative_eq_zero (by omega)
    | succ j ih =>
      intro hj
      have hnext : derivative (derivative^[n - (j + 1)] D) = 0 := by
        rw [← Function.iterate_succ_apply' derivative]
        convert ih (by omega) using 2
        omega
      have hconst := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hnext)
      set c := (derivative^[n - (j + 1)] D).coeff 0
      have h0 := horth (n - (j + 1)) (by omega)
      rw [integral_rbmPsi_mul X0 ht, hconst] at h0
      simp only [eval_C] at h0
      rw [integral_mul_const, integral_rbmHeat_sub ht, one_mul] at h0
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (pow_ne_zero _ (by norm_num))
        · exact h
      rw [hconst, hc, C_0]
  simpa using key n le_rfl

/-- NQR Prop. 5.6: the functions `Φ^n_k` defined by (1) and (2) of Thm. 5.1 are
`e^{−t∂²/2} h^n_k(0, ·)`. Part 1: these polynomials satisfy (2) and (1); part 2: (1) and (2)
determine the family `(Φ^n_ℓ)_{ℓ < n}`. -/
theorem rbmPhi_spec (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∀ k < n, (rbmPhi X0 t n k).natDegree ≤ n - 1) ∧
    (∀ k < n, ∀ ℓ < n,
      ∫ x, rbmPsi X0 t n k x * (rbmPhi X0 t n ℓ).eval x = if k = ℓ then 1 else 0) ∧
    ∀ Φ : ℕ → ℝ[X], (∀ ℓ < n, (Φ ℓ).natDegree ≤ n - 1) →
      (∀ k < n, ∀ ℓ < n, ∫ x, rbmPsi X0 t n k x * (Φ ℓ).eval x = if k = ℓ then 1 else 0) →
      ∀ ℓ < n, Φ ℓ = rbmPhi X0 t n ℓ := by
  refine ⟨fun k hk => (natDegree_rbmPhi_le X0 t n k).trans (by omega),
    fun k _ ℓ _ => integral_rbmPsi_mul_rbmPhi X0 ht n k ℓ, fun Φ hdeg horth ℓ hℓ => ?_⟩
  have hD := eq_zero_of_integral_rbmPsi_mul X0 ht (n := n) (D := Φ ℓ - rbmPhi X0 t n ℓ) ?_ ?_
  · exact sub_eq_zero.mp hD
  · exact (natDegree_sub_le _ _).trans_lt
      (max_lt ((hdeg ℓ hℓ).trans_lt (by omega))
        ((natDegree_rbmPhi_le X0 t n ℓ).trans_lt hℓ))
  · intro k hk
    simp only [eval_sub, mul_sub]
    rw [integral_sub (integrable_rbmPsi_mul X0 ht n k _) (integrable_rbmPsi_mul X0 ht n k _),
      horth k hk ℓ hℓ, integral_rbmPsi_mul_rbmPhi X0 ht, sub_self]

end KPZIdentification.RBM.Formula

end
