/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Package1
public import LeanPool.ExpAlpha.FormSmall

/-!
# Smallness of the approximating forms with the integral coefficients q_{m,i}.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

local notation "φ" => algebraMap (𝓞 K) K

theorem norm_exp_le_exp_norm' (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  classical
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  exact Complex.re_le_norm z

theorem forms_qI_le (τ : K →+* ℂ) (b : 𝔅 → K) (cI : Fin n → 𝔅 → 𝓞 K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (D : ℕ) (hD1 : 1 ≤ D) (ωI : Fin n × Ω → 𝓞 K)
    (hωI : ∀ a, φ (ωI a) = φ ((D : ℕ) : 𝓞 K) * omG n Ω a)
    (g : Fin n × Ω → ℕ → 𝓞 K) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (T M0 m : ℕ) (hm : m ≤ M0) (hHM : H + M0 ≤ T)
    (hrows : ∀ A : Γ, (fun p => CmG b (fun i β => φ (cI i β)) Ω Γ A p)
      ∈ vanishG (omG n Ω) (polyOf φ g H) 0 T)
    (R Cc Bh : ℝ) (hR0 : 0 ≤ R) (hCc0 : 0 ≤ Cc) (hBh0 : 0 ≤ Bh)
    (hRω : ∀ a, ‖τ (omG n Ω a)‖ ≤ R) (hRA : ∀ A : Γ, ‖τ (A : K)‖ ≤ R)
    (hL : ∀ (A : Γ) a, ‖τ (CmG b (fun i β => φ (cI i β)) Ω Γ A a)‖ ≤ Cc)
    (hBg : ∀ a k, ‖τ (φ (g a k))‖ ≤ Bh) :
    ‖∑ i, τ (φ (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
        * (∑ β, τ (φ (cI i β)) * Complex.exp (τ (b β)))‖
      ≤ (H.factorial : ℝ) * (D : ℝ) ^ M0 * ((Γ.card : ℝ) * (Real.exp R *
          ((Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T))))) := by
  classical
  have e1 : ∀ i, τ (φ (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
      = (H.factorial : ℂ) * (D : ℂ) ^ m * τ (pm Ω (polyOf φ g H) m i) := by
    intro i
    rw [map_qI φ _ ωI hωI g H hg m i, τ.map_mul, τ.map_mul, map_natCast, map_pow, map_natCast,
      map_natCast]
  have e2 : ∑ i, τ (φ (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
        * (∑ β, τ (φ (cI i β)) * Complex.exp (τ (b β)))
      = (H.factorial : ℂ) * (D : ℂ) ^ m * ∑ A : Γ, Complex.exp (τ (A : K))
          * Lam τ b (fun i β => φ (cI i β)) Ω Γ (polyOf φ g H) m A := by
    rw [← forms_identity τ b (fun i β => φ (cI i β)) Ω Γ hΩ (polyOf φ g H) m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [e1 i]
    ring
  rw [e2, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hDm : (D : ℝ) ^ m ≤ (D : ℝ) ^ M0 := pow_le_pow_right₀ hD1' hm
  have h1R : (1 : ℝ) ≤ 1 + R := by linarith
  have h1R0 : (0 : ℝ) ≤ 1 + R := by linarith
  have hLam : ∀ A : Γ, ‖Lam τ b (fun i β => φ (cI i β)) Ω Γ (polyOf φ g H) m A‖
      ≤ (Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T)) := by
    intro A
    have hGm := norm_Gm_le τ (omG n Ω) (fun a k => φ (g a k)) Bh R hBg hRω hR0 m
    have hf := norm_form_le τ (omG n Ω) (polyOf φ g H)
      (fun p => CmG b (fun i β => φ (cI i β)) Ω Γ A p) T m (hrows A) ((1 + R) ^ m * Bh) R Cc
      (fun a => (natDegree_Q_polyOf_le φ (omG n Ω) g H m a).trans (by omega))
      (fun a k => by
        rw [coeff_Q_polyOf φ (omG n Ω) g H hg, map_div₀, map_natCast, norm_div,
          Complex.norm_natCast]
        exact div_le_div₀ ((norm_nonneg _).trans (hGm a k)) (hGm a k)
          (by exact_mod_cast Nat.factorial_pos k) le_rfl)
      hRω hR0 (hL A)
    refine hf.trans ?_
    have hf1 : (0 : ℝ) < ((T - m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < ((T - M0).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf12 : ((T - M0).factorial : ℝ) ≤ ((T - m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hX2 : 0 ≤ (1 + R) ^ M0 * Bh * Real.exp R :=
      mul_nonneg (mul_nonneg (pow_nonneg h1R0 _) hBh0) (Real.exp_pos _).le
    have h1 : (1 + R) ^ m * Bh * Real.exp R ≤ (1 + R) ^ M0 * Bh * Real.exp R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1R hm) hBh0) (Real.exp_pos _).le
    have h2 : (1 + R) ^ m * Bh * Real.exp R / ((T - m).factorial : ℝ)
        ≤ (1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) :=
      div_le_div₀ hX2 h1 hf2 hf12
    have h3 : (1 + R) ^ (T - m) ≤ (1 + R) ^ T := pow_le_pow_right₀ h1R (Nat.sub_le _ _)
    have h4 : (1 + R) ^ m * Bh * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m)
        ≤ (1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T :=
      mul_le_mul h2 h3 (pow_nonneg h1R0 _) (div_nonneg hX2 hf2.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hCc0) (Nat.cast_nonneg _)
  have hLamB0 : 0 ≤ (Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCc0 (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg h1R0 _) hBh0) (Real.exp_pos _).le)
      (Nat.cast_nonneg _)) (pow_nonneg h1R0 _)))
  have hsumA : ‖∑ A : Γ, Complex.exp (τ (A : K))
        * Lam τ b (fun i β => φ (cI i β)) Ω Γ (polyOf φ g H) m A‖
      ≤ (Γ.card : ℝ) * (Real.exp R * ((Fintype.card (Fin n × Ω) : ℝ) * (Cc *
          ((1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T)))) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ A ∈ (Finset.univ : Finset Γ), ‖Complex.exp (τ (A : K))
          * Lam τ b (fun i β => φ (cI i β)) Ω Γ (polyOf φ g H) m A‖
        ≤ Real.exp R * ((Fintype.card (Fin n × Ω) : ℝ) * (Cc *
          ((1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T))) := by
      intro A _
      rw [norm_mul]
      have hE : ‖Complex.exp (τ (A : K))‖ ≤ Real.exp R :=
        (norm_exp_le_exp_norm' _).trans (Real.exp_le_exp.mpr (hRA A))
      exact mul_le_mul hE (hLam A) (norm_nonneg _) (Real.exp_pos _).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hDm (Nat.cast_nonneg _)) hsumA (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end ExpAlpha
