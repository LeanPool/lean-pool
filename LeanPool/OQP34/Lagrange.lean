/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Spectral projections of an operator with three eigenvalues

Let `B` be a self-adjoint operator with `B (B - u) (B - v) = 0`, where `0`, `u`, `v` are
distinct reals. The Lagrange polynomials

`e₁ = B (B - v) / (u (u - v))`, `e₂ = B (B - u) / (v (v - u))`, `e₀ = 1 - e₁ - e₂`

are orthogonal projections, `e₀ + e₁ + e₂ = 1` and `B = u e₁ + v e₂`.

* `OQP34.exists_pvm_of_cubic`: a family of such operators, one per setting, is
  `x ↦ u x • E x 1 + v x • E x 2` for a complete projection-valued measure `E` with three
  outcomes.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap

namespace OQP34

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Lagrange

variable (B : K →L[ℂ] K) (u v : ℝ)

/-- `e₁ = B (B - v) / (u (u - v))`. -/
def lag1 : K →L[ℂ] K := (((u * (u - v))⁻¹ : ℝ) : ℂ) • (B * (B - (v : ℂ) • 1))

/-- `e₂ = B (B - u) / (v (v - u))`. -/
def lag2 : K →L[ℂ] K := (((v * (v - u))⁻¹ : ℝ) : ℂ) • (B * (B - (u : ℂ) • 1))

/-- `e₀ = 1 - e₁ - e₂`. -/
def lag0 : K →L[ℂ] K := 1 - lag1 B u v - lag2 B u v

variable {B u v}

omit [CompleteSpace K] in
theorem comm_sub_smul_one (B : K →L[ℂ] K) (c : ℂ) : (B - c • 1) * B = B * (B - c • 1) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

omit [CompleteSpace K] in
theorem comm_sub_sub (B : K →L[ℂ] K) (c d : ℂ) :
    (B - c • 1) * (B - d • 1) = (B - d • 1) * (B - c • 1) := by
  have hB1 : ∀ e : ℂ, Commute B (e • (1 : K →L[ℂ] K)) := fun e => (Commute.one_right B).smul_right e
  have h11 : Commute (c • (1 : K →L[ℂ] K)) (d • 1) :=
    ((Commute.one_right _).smul_right d).smul_left c
  exact (((Commute.refl B).sub_right (hB1 d)).sub_left ((hB1 c).symm.sub_right h11)).eq

omit [CompleteSpace K] in
/-- If `B Z = λ Z`, then `(B - μ) Z = (λ - μ) Z`. -/
theorem sub_smul_mul_of_eigen {Z : K →L[ℂ] K} {lam : ℂ} (h : B * Z = lam • Z) (μ : ℂ) :
    (B - μ • 1) * Z = (lam - μ) • Z := by
  rw [sub_mul, h, smul_mul_assoc, one_mul, sub_smul]

omit [CompleteSpace K] in
/-- If `B Z = λ Z`, then `B (B - μ) Z = λ (λ - μ) Z`. -/
theorem quad_mul_of_eigen {Z : K →L[ℂ] K} {lam : ℂ} (h : B * Z = lam • Z) (μ : ℂ) :
    (B * (B - μ • 1)) * Z = (lam * (lam - μ)) • Z := by
  rw [mul_assoc, sub_smul_mul_of_eigen h, mul_smul_comm, h, smul_smul, mul_comm]

omit [CompleteSpace K] in
theorem lag1_eigen (hcub : B * (B - (u : ℂ) • 1) * (B - (v : ℂ) • 1) = 0) :
    B * lag1 B u v = (u : ℂ) • lag1 B u v := by
  have h : (B - (u : ℂ) • 1) * lag1 B u v = 0 := by
    rw [lag1, mul_smul_comm, ← mul_assoc, comm_sub_smul_one, hcub, smul_zero]
  rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h

omit [CompleteSpace K] in
theorem lag2_eigen (hcub : B * (B - (u : ℂ) • 1) * (B - (v : ℂ) • 1) = 0) :
    B * lag2 B u v = (v : ℂ) • lag2 B u v := by
  have h : (B - (v : ℂ) • 1) * lag2 B u v = 0 := by
    rw [lag2, mul_smul_comm, ← mul_assoc, comm_sub_smul_one, mul_assoc, comm_sub_sub,
      ← mul_assoc, hcub, smul_zero]
  rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h

variable (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
  (hcub : B * (B - (u : ℂ) • 1) * (B - (v : ℂ) • 1) = 0)
include hu hv huv hcub

omit hv [CompleteSpace K] in
theorem lag1_mul_lag1 : lag1 B u v * lag1 B u v = lag1 B u v := by
  nth_rewrite 1 [lag1]
  rw [smul_mul_assoc, quad_mul_of_eigen (lag1_eigen hcub), smul_smul]
  have : (((u * (u - v))⁻¹ : ℝ) : ℂ) * ((u : ℂ) * ((u : ℂ) - (v : ℂ))) = 1 := by
    have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀
      (mul_ne_zero hu h1), Complex.ofReal_one]
  rw [this, one_smul]

omit hu [CompleteSpace K] in
theorem lag2_mul_lag2 : lag2 B u v * lag2 B u v = lag2 B u v := by
  nth_rewrite 1 [lag2]
  rw [smul_mul_assoc, quad_mul_of_eigen (lag2_eigen hcub), smul_smul]
  have : (((v * (v - u))⁻¹ : ℝ) : ℂ) * ((v : ℂ) * ((v : ℂ) - (u : ℂ))) = 1 := by
    have h1 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀
      (mul_ne_zero hv h1), Complex.ofReal_one]
  rw [this, one_smul]

omit hu hv huv [CompleteSpace K] in
theorem lag1_mul_lag2 : lag1 B u v * lag2 B u v = 0 := by
  rw [lag1, smul_mul_assoc, quad_mul_of_eigen (lag2_eigen hcub), sub_self, mul_zero, zero_smul,
    smul_zero]

omit hu hv huv [CompleteSpace K] in
theorem lag2_mul_lag1 : lag2 B u v * lag1 B u v = 0 := by
  rw [lag2, smul_mul_assoc, quad_mul_of_eigen (lag1_eigen hcub), sub_self, mul_zero, zero_smul,
    smul_zero]

omit hcub [CompleteSpace K] in
theorem eq_lag_combination : B = (u : ℂ) • lag1 B u v + (v : ℂ) • lag2 B u v := by
  have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h2 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have ha : (u : ℂ) * (((u * (u - v))⁻¹ : ℝ) : ℂ) + (v : ℂ) * (((v * (v - u))⁻¹ : ℝ) : ℂ) = 0 := by
    push_cast
    field_simp [show (u : ℂ) ≠ 0 by exact_mod_cast hu, show (v : ℂ) ≠ 0 by exact_mod_cast hv,
      sub_ne_zero.mpr (show (u : ℂ) ≠ v by exact_mod_cast huv),
      sub_ne_zero.mpr (show (v : ℂ) ≠ u by exact_mod_cast (Ne.symm huv))]
    ring
  have hb : (u : ℂ) * (((u * (u - v))⁻¹ : ℝ) : ℂ) * (v : ℂ) +
      (v : ℂ) * (((v * (v - u))⁻¹ : ℝ) : ℂ) * (u : ℂ) = -1 := by
    push_cast
    field_simp [show (u : ℂ) ≠ 0 by exact_mod_cast hu, show (v : ℂ) ≠ 0 by exact_mod_cast hv,
      sub_ne_zero.mpr (show (u : ℂ) ≠ v by exact_mod_cast huv),
      sub_ne_zero.mpr (show (v : ℂ) ≠ u by exact_mod_cast (Ne.symm huv))]
    ring
  have key : (u : ℂ) • lag1 B u v + (v : ℂ) • lag2 B u v =
      ((u : ℂ) * (((u * (u - v))⁻¹ : ℝ) : ℂ) + (v : ℂ) * (((v * (v - u))⁻¹ : ℝ) : ℂ)) • (B * B) -
      ((u : ℂ) * (((u * (u - v))⁻¹ : ℝ) : ℂ) * (v : ℂ) +
        (v : ℂ) * (((v * (v - u))⁻¹ : ℝ) : ℂ) * (u : ℂ)) • B := by
    simp only [lag1, lag2, mul_sub, mul_smul_comm, mul_one]
    module
  rw [key, ha, hb, zero_smul, zero_sub, neg_smul, one_smul, neg_neg]

omit hu hv huv hcub in
theorem isSelfAdjoint_quad (hB : IsSelfAdjoint B) (c : ℝ) (μ : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (B * (B - (μ : ℂ) • 1))) := by
  have hBμ : IsSelfAdjoint (B - (μ : ℂ) • 1) := by
    refine hB.sub (IsSelfAdjoint.smul ?_ (IsSelfAdjoint.one _))
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  rw [IsSelfAdjoint, star_smul, star_mul, hB.star_eq, hBμ.star_eq, comm_sub_smul_one,
    Complex.star_def, Complex.conj_ofReal]

end Lagrange

/-- A family of self-adjoint operators `B x` with `B x (B x - u x) (B x - v x) = 0`, where
`0`, `u x`, `v x` are distinct, is `u x • E x 1 + v x • E x 2` for a complete
projection-valued measure `E` with three outcomes. -/
theorem exists_pvm_of_cubic (B : Setting → K →L[ℂ] K) (u v : Setting → ℝ)
    (hB : ∀ x, IsSelfAdjoint (B x))
    (hcub : ∀ x, B x * (B x - (u x : ℂ) • 1) * (B x - (v x : ℂ) • 1) = 0)
    (hu : ∀ x, u x ≠ 0) (hv : ∀ x, v x ≠ 0) (huv : ∀ x, u x ≠ v x) :
    ∃ E : Setting → Outcome → K →L[ℂ] K, IsCompletePVMSystem K E ∧
      ∀ x, B x = (u x : ℂ) • E x 1 + (v x : ℂ) • E x 2 := by
  let E : Setting → Outcome → K →L[ℂ] K := fun x =>
    ![lag0 (B x) (u x) (v x), lag1 (B x) (u x) (v x), lag2 (B x) (u x) (v x)]
  have h11 := fun x => lag1_mul_lag1 (hu x) (huv x) (hcub x)
  have h22 := fun x => lag2_mul_lag2 (hv x) (huv x) (hcub x)
  have h12 := fun x => lag1_mul_lag2 (hcub x)
  have h21 := fun x => lag2_mul_lag1 (hcub x)
  have hsa1 : ∀ x, IsSelfAdjoint (lag1 (B x) (u x) (v x)) := fun x =>
    isSelfAdjoint_quad (hB x) _ _
  have hsa2 : ∀ x, IsSelfAdjoint (lag2 (B x) (u x) (v x)) := fun x =>
    isSelfAdjoint_quad (hB x) _ _
  have hsa0 : ∀ x, IsSelfAdjoint (lag0 (B x) (u x) (v x)) := fun x =>
    ((IsSelfAdjoint.one _).sub (hsa1 x)).sub (hsa2 x)
  refine ⟨E, ⟨?_, ?_, ?_⟩, fun x => eq_lag_combination (hu x) (hv x) (huv x)⟩
  · intro x a
    fin_cases a
    · refine ⟨?_, hsa0 x⟩
      change lag0 _ _ _ * lag0 _ _ _ = lag0 _ _ _
      simp only [lag0, sub_mul, mul_sub, one_mul, mul_one, h11, h22, h12, h21]
      abel
    · exact ⟨h11 x, hsa1 x⟩
    · exact ⟨h22 x, hsa2 x⟩
  · intro x a₁ a₂ hne
    fin_cases a₁ <;> fin_cases a₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
      simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [lag0, sub_mul, mul_sub, one_mul, mul_one, h11, h22, h12, h21] <;> abel
  · intro x
    simp only [Fin.sum_univ_three, E, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, lag0]
    abel

end OQP34
