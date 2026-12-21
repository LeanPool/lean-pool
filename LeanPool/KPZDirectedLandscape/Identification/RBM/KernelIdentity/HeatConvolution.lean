/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Hermite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The modes `Ψ^n_{n−k}` as heat-kernel integrals of `∂^{−k}(·, X₀(k))`

Step (i) of the assembly of NQR Thm 2.1 from Thm 5.1 (PK4 memo §3.3): for `k ≥ 1`,
`∫ ψ_n(t, η − x) ∂^{−k}(η, X₀(k)) dη = Ψ^n_{n−k}(x)`, where `ψ_n(t, η − x) = ∂_x^n p_t(x − η)`
(NQR (2.5)). This is the row identity behind NQR (5.8), with the corrected factor `∂^{n_i}`.

Proof: `∂_z ψ_k(t, z) = −ψ_{k+1}(t, z)`, so integrating by parts in `η` on `(X₀(k), ∞)` lowers
both `n` and `k` by one; the case `k = 1` is the fundamental theorem of calculus and the case
`n = 0` is the reflection `η ↦ x + X₀(k) − η`.
-/

public section

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

namespace KPZIdentification.RBM.KernelIdentity

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

/-- `∂_z ψ_k(t, z) = −ψ_{k+1}(t, z)`. -/
theorem hasDerivAt_rbmHermitePsi {t : ℝ} (ht : 0 < t) (k : ℕ) (z : ℝ) :
    HasDerivAt (rbmHermitePsi t k) (-rbmHermitePsi t (k + 1) z) z := by
  have hs2 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = 1 / t := by
    rw [← mul_inv, Real.mul_self_sqrt ht.le, one_div]
  have hfun : rbmHermitePsi t k = fun z => (Real.sqrt t)⁻¹ ^ k * rbmHeat t z *
      (rbmHermiteReal k).eval (z * (Real.sqrt t)⁻¹) := by
    funext z
    rw [rbmHermitePsi, aeval_hermite_eq, div_eq_mul_inv]
  have h1 : HasDerivAt (fun y => rbmHeat t y) (-z / t * rbmHeat t z) z := by
    simpa only [sub_zero] using hasDerivAt_rbmHeat_sub ht 0 z
  have h2 : HasDerivAt (fun y => (rbmHermiteReal k).eval (y * (Real.sqrt t)⁻¹))
      ((derivative (rbmHermiteReal k)).eval (z * (Real.sqrt t)⁻¹) * (Real.sqrt t)⁻¹) z :=
    HasDerivAt.comp (h₂ := fun u => (rbmHermiteReal k).eval u) z
      ((rbmHermiteReal k).hasDerivAt (z * (Real.sqrt t)⁻¹)) (hasDerivAt_mul_const _)
  rw [hfun]
  convert (h1.const_mul ((Real.sqrt t)⁻¹ ^ k)).mul h2 using 1
  rw [rbmHermitePsi, aeval_hermite_eq, div_eq_mul_inv, eval_rbmHermiteReal_succ,
    show -z / t = -z * ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) by rw [hs2]; ring]
  ring

theorem hasDerivAt_rbmHermitePsi_sub {t : ℝ} (ht : 0 < t) (k : ℕ) (x η : ℝ) :
    HasDerivAt (fun η => rbmHermitePsi t k (η - x)) (-rbmHermitePsi t (k + 1) (η - x)) η :=
  (hasDerivAt_rbmHermitePsi ht k (η - x)).comp_sub_const η x

/-- The Gaussian-Hermite functions are integrable against polynomials. -/
theorem integrable_rbmHermitePsi_sub_mul_eval {t : ℝ} (ht : 0 < t) (k : ℕ) (x : ℝ) (q : ℝ[X]) :
    Integrable fun η => rbmHermitePsi t k (η - x) * q.eval η := by
  refine (integrable_eval_mul_rbmHeat_sub ht x (C ((Real.sqrt t)⁻¹ ^ k) *
    (rbmHermiteReal k).comp ((X - C x) * C (Real.sqrt t)⁻¹) * q)).congr
      (Eventually.of_forall fun η => ?_)
  simp only [rbmHermitePsi, aeval_hermite_eq, div_eq_mul_inv, eval_mul, eval_C, eval_comp,
    eval_sub, eval_X]
  ring

/-- `∂^{−(j+1)}(·, a)` is the polynomial `(η − a)^j / j!` cut to `η > a`. -/
theorem rbmInvDeriv_eq_indicator (j : ℕ) (a η : ℝ) :
    rbmInvDeriv (j + 1) η a =
      (Ioi a).indicator (fun η => (C ((j.factorial : ℝ)⁻¹) * (X - C a) ^ j).eval η) η := by
  simp only [rbmInvDeriv, indicator, mem_Ioi, Nat.add_sub_cancel, eval_mul, eval_C, eval_pow,
    eval_sub, eval_X, div_eq_inv_mul]

private theorem mul_rbmInvDeriv_eq (g : ℝ → ℝ) (j : ℕ) (a : ℝ) :
    (fun η => g η * rbmInvDeriv (j + 1) η a) = (Ioi a).indicator
      (fun η => g η * (C ((j.factorial : ℝ)⁻¹) * (X - C a) ^ j).eval η) := by
  funext η
  rw [rbmInvDeriv_eq_indicator, indicator_mul_right]

theorem integrable_rbmHermitePsi_sub_mul_rbmInvDeriv {t : ℝ} (ht : 0 < t) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (x a : ℝ) :
    Integrable fun η => rbmHermitePsi t n (η - x) * rbmInvDeriv k η a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [mul_rbmInvDeriv_eq]
  exact (integrable_rbmHermitePsi_sub_mul_eval ht n x _).indicator measurableSet_Ioi

private theorem integral_mul_rbmInvDeriv (g : ℝ → ℝ) (j : ℕ) (a : ℝ) :
    ∫ η, g η * rbmInvDeriv (j + 1) η a =
      ∫ η in Ioi a, g η * (C ((j.factorial : ℝ)⁻¹) * (X - C a) ^ j).eval η := by
  rw [mul_rbmInvDeriv_eq, integral_indicator measurableSet_Ioi]

private theorem derivative_invDeriv_poly (j : ℕ) (a : ℝ) :
    derivative (C (((j + 1).factorial : ℝ)⁻¹) * (X - C a) ^ (j + 1)) =
      C ((j.factorial : ℝ)⁻¹) * (X - C a) ^ j := by
  rw [derivative_C_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, ← mul_assoc,
    ← C_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The case `k = 1`: `∫_a^∞ ψ_{n+1}(t, η − x) dη = ψ_n(t, a − x)`. -/
private theorem integral_succ_one {t : ℝ} (ht : 0 < t) (n : ℕ) (x a : ℝ) :
    ∫ η, rbmHermitePsi t (n + 1) (η - x) * rbmInvDeriv 1 η a = rbmHermitePsi t n (a - x) := by
  have hi (k : ℕ) : Integrable fun η => rbmHermitePsi t k (η - x) := by
    simpa only [eval_one, mul_one] using integrable_rbmHermitePsi_sub_mul_eval ht k x 1
  have hd := fun η (_ : η ∈ Ioi a) => hasDerivAt_rbmHermitePsi_sub ht n x η
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun η (_ : η ∈ Ici a) => hasDerivAt_rbmHermitePsi_sub ht n x η) (hi (n + 1)).neg.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd (hi (n + 1)).neg.integrableOn
      (hi n).integrableOn)
  rw [integral_neg, zero_sub, neg_inj] at h
  rw [← h, integral_mul_rbmInvDeriv _ 0]
  simp

/-- Integration by parts in `η`: both indices drop by one. -/
private theorem integral_succ_succ {t : ℝ} (ht : 0 < t) (n j : ℕ) (x a : ℝ) :
    ∫ η, rbmHermitePsi t (n + 1) (η - x) * rbmInvDeriv (j + 2) η a =
      ∫ η, rbmHermitePsi t n (η - x) * rbmInvDeriv (j + 1) η a := by
  rw [integral_mul_rbmInvDeriv _ (j + 1), integral_mul_rbmInvDeriv _ j]
  set P : ℝ[X] := C (((j + 1).factorial : ℝ)⁻¹) * (X - C a) ^ (j + 1) with hP
  rw [← derivative_invDeriv_poly j a, ← hP]
  have hPa : P.eval a = 0 := by simp [hP]
  have i1 := (integrable_rbmHermitePsi_sub_mul_eval ht (n + 1) x P).integrableOn (s := Ioi a)
  have i2 := (integrable_rbmHermitePsi_sub_mul_eval ht n x (derivative P)).integrableOn
    (s := Ioi a)
  have hd (η : ℝ) : HasDerivAt (fun η => rbmHermitePsi t n (η - x) * P.eval η)
      (-rbmHermitePsi t (n + 1) (η - x) * P.eval η +
        rbmHermitePsi t n (η - x) * (derivative P).eval η) η :=
    (hasDerivAt_rbmHermitePsi_sub ht n x η).mul (P.hasDerivAt η)
  have i1' : IntegrableOn (fun η => -rbmHermitePsi t (n + 1) (η - x) * P.eval η) (Ioi a) := by
    simp only [neg_mul]
    exact i1.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun η (_ : η ∈ Ici a) => hd η) (i1'.add i2)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun η (_ : η ∈ Ioi a) => hd η) (i1'.add i2)
      (integrable_rbmHermitePsi_sub_mul_eval ht n x P).integrableOn)
  rw [integral_add i1' i2, hPa, mul_zero, sub_zero] at h
  simp only [neg_mul, integral_neg] at h
  linarith

/-- The case `n = 0`: the reflection `η ↦ x + a − η`. -/
private theorem integral_zero_left (t : ℝ) (k : ℕ) (x a : ℝ) :
    ∫ η, rbmHermitePsi t 0 (η - x) * rbmInvDeriv k η a =
      ∫ y, rbmInvDeriv k x y * rbmHeat t (y - a) := by
  rw [← integral_sub_left_eq_self (fun y => rbmInvDeriv k x y * rbmHeat t (y - a)) volume (x + a)]
  congr 1
  funext η
  have h1 : rbmHermitePsi t 0 (η - x) = rbmHeat t (x + a - η - a) := by
    rw [show x + a - η - a = -(η - x) by ring, rbmHeat_neg]
    simp [rbmHermitePsi]
  have h2 : rbmInvDeriv k x (x + a - η) = rbmInvDeriv k η a := by
    have hiff : x + a - η < x ↔ a < η := by constructor <;> intro h <;> linarith
    simp only [rbmInvDeriv, hiff, show x - (x + a - η) = η - a by ring]
  rw [h1, h2, mul_comm]

/-- `∫ ψ_n(t, η − x) ∂^{−k}(η, a) dη = [∂^{n−k} e^{t∂²/2}](x, a)` for `k ≥ 1`. -/
theorem integral_rbmHermitePsi_mul_rbmInvDeriv {t : ℝ} (ht : 0 < t) (x a : ℝ) :
    ∀ (n k : ℕ), 1 ≤ k → ∫ η, rbmHermitePsi t n (η - x) * rbmInvDeriv k η a =
      if k ≤ n then rbmHermitePsi t (n - k) (a - x)
      else ∫ y, rbmInvDeriv (k - n) x y * rbmHeat t (y - a) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [integral_zero_left, ite_eq_right (by omega), Nat.sub_zero]
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases j with
    | zero =>
      rw [zero_add, integral_succ_one ht, ite_eq_left (by omega), Nat.add_sub_cancel]
    | succ j =>
      rw [integral_succ_succ ht, ih (j + 1) (by omega)]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- Step (i): `∫ ψ_n(t, η − x) ∂^{−k}(η, X₀(k)) dη = Ψ^n_{n−k}(x)` for `k ≥ 1`. -/
theorem integral_rbmHermitePsi_mul_rbmInvDeriv_eq_rbmPsiInt (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∫ η, rbmHermitePsi t n (η - x) * rbmInvDeriv k η (X0 k) =
      rbmPsiInt X0 t n ((n : ℤ) - k) x := by
  rw [integral_rbmHermitePsi_mul_rbmInvDeriv ht x (X0 k) n k hk, rbmPsiInt]
  by_cases h : k ≤ n
  · rw [ite_eq_left h, ite_eq_left (by omega), rbmPsi,
      iteratedDeriv_rbmHeat_sub_eq_rbmHermitePsi ht, show ((n : ℤ) - k).toNat = n - k by omega,
      Nat.sub_sub_self h]
  · rw [ite_eq_right h, ite_eq_right (by omega), show (-((n : ℤ) - k)).toNat = k - n by omega,
      Nat.add_sub_cancel' (by omega)]

end KPZIdentification.RBM.KernelIdentity

end
