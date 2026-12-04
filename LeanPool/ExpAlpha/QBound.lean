/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.SiegelMat
public import LeanPool.ExpAlpha.HouseAux

/-!
# Coefficients, heights and integrality of the derivative polynomials Q_m for P = polyOf φ g H.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι : Type*}

/-- `G_0(k) = g'(k)`, `G_{m+1}(k) = G_m(k+1) + ω G_m(k)`; then `[x^k] Q_m = G_m(k)/k!` -/
noncomputable def Gm (ω : ι → K) (g' : ι → ℕ → K) : ℕ → ι → ℕ → K
  | 0, a, k => g' a k
  | m + 1, a, k => Gm ω g' m a (k + 1) + ω a * Gm ω g' m a k

omit [CharZero K] in
theorem Gm_zero (ω : ι → K) (g' : ι → ℕ → K) (a : ι) (k : ℕ) : Gm ω g' 0 a k = g' a k := rfl

omit [CharZero K] in
theorem Gm_succ (ω : ι → K) (g' : ι → ℕ → K) (m : ℕ) (a : ι) (k : ℕ) :
    Gm ω g' (m + 1) a k = Gm ω g' m a (k + 1) + ω a * Gm ω g' m a k := rfl

theorem coeff_Q_polyOf (ω : ι → K) (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (m : ℕ) (a : ι) (k : ℕ) :
    (Q ω (polyOf φ g H) m a).coeff k
      = Gm ω (fun a k => φ (g a k)) m a k / (k.factorial : K) := by
  classical
  induction m generalizing k with
  | zero => rw [Q_zero, coeff_polyOf φ g H hg, Gm_zero]
  | succ m ih =>
    rw [Q_succ, Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
      ih, ih, Gm_succ]
    have h1 : ((k : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have h2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ]
    push_cast
    field_simp

omit [CharZero K] in
theorem natDegree_Q_polyOf_le (ω : ι → K) (g : ι → ℕ → R) (H m : ℕ) (a : ι) :
    (Q ω (polyOf φ g H) m a).natDegree ≤ H :=
  (natDegree_iterate_twist_le (ω a) (polyOf φ g H a) m).trans (natDegree_polyOf_le φ g H a)

theorem eval_one_Q_polyOf (ω : ι → K) (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (m : ℕ) (a : ι) :
    (Q ω (polyOf φ g H) m a).eval 1
      = ∑ k ∈ Finset.range (H + 1), Gm ω (fun a k => φ (g a k)) m a k / (k.factorial : K) := by
  classical
  have hd : (Q ω (polyOf φ g H) m a).natDegree < H + 1 :=
    Nat.lt_succ_of_le (natDegree_Q_polyOf_le φ ω g H m a)
  rw [Polynomial.eval_eq_sum_range' hd]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, coeff_Q_polyOf φ ω g H hg]

theorem norm_Gm_le (τ : K →+* ℂ) (ω : ι → K) (g' : ι → ℕ → K) (Bg Rr : ℝ)
    (hg : ∀ a k, ‖τ (g' a k)‖ ≤ Bg) (hR : ∀ a, ‖τ (ω a)‖ ≤ Rr) (hR0 : 0 ≤ Rr) :
    ∀ m a k, ‖τ (Gm ω g' m a k)‖ ≤ (1 + Rr) ^ m * Bg := by
  classical
  intro m
  induction m with
  | zero =>
    intro a k
    rw [Gm_zero, pow_zero, one_mul]
    exact hg a k
  | succ m ih =>
    intro a k
    rw [Gm_succ, map_add, τ.map_mul]
    have h1 := ih a (k + 1)
    have h2 := ih a k
    have h3 : ‖τ (ω a) * τ (Gm ω g' m a k)‖ ≤ Rr * ((1 + Rr) ^ m * Bg) := by
      rw [norm_mul]
      exact mul_le_mul (hR a) h2 (norm_nonneg _) hR0
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add h1 h3).trans (le_of_eq ?_)
    ring

/-- the integral version: `GI_m = D^m G_m` -/
noncomputable def GI (D : R) (ωI : ι → R) (g : ι → ℕ → R) : ℕ → ι → ℕ → R
  | 0, a, k => g a k
  | m + 1, a, k => D * GI D ωI g m a (k + 1) + ωI a * GI D ωI g m a k

theorem GI_zero (D : R) (ωI : ι → R) (g : ι → ℕ → R) (a : ι) (k : ℕ) :
    GI D ωI g 0 a k = g a k := rfl

theorem GI_succ (D : R) (ωI : ι → R) (g : ι → ℕ → R) (m : ℕ) (a : ι) (k : ℕ) :
    GI D ωI g (m + 1) a k = D * GI D ωI g m a (k + 1) + ωI a * GI D ωI g m a k := rfl

omit [CharZero K] in
theorem map_GI (ω : ι → K) (D : R) (ωI : ι → R) (hωI : ∀ a, φ (ωI a) = φ D * ω a)
    (g : ι → ℕ → R) : ∀ m a k,
    φ (GI D ωI g m a k) = φ D ^ m * Gm ω (fun a k => φ (g a k)) m a k := by
  classical
  intro m
  induction m with
  | zero =>
    intro a k
    rw [GI_zero, Gm_zero, pow_zero, one_mul]
  | succ m ih =>
    intro a k
    rw [GI_succ, Gm_succ, map_add, φ.map_mul, φ.map_mul, ih, ih, hωI]
    ring

/-- `H! D^m Q_m(1)` is integral -/
theorem eval_one_Q_integral (ω : ι → K) (D : R) (ωI : ι → R) (hωI : ∀ a, φ (ωI a) = φ D * ω a)
    (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (a : ι) :
    (H.factorial : K) * φ D ^ m * (Q ω (polyOf φ g H) m a).eval 1
      = φ (∑ k ∈ Finset.range (H + 1),
          ((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k) := by
  classical
  rw [eval_one_Q_polyOf φ ω g H hg, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ H := by
    have := Finset.mem_range.mp hk
    omega
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [φ.map_mul, map_natCast, map_GI φ ω D ωI hωI g,
    Nat.cast_div (Nat.factorial_dvd_factorial hk') hk0]
  ring

end ExpAlpha

namespace ExpAlpha
open NumberField
variable {K : Type*} [Field K] [NumberField K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι : Type*}

theorem house_GI_le (D : R) (ωI : ι → R) (g : ι → ℕ → R) (hD Rh Bh : ℝ)
    (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh) (hDb : house (φ D) ≤ hD) (hRb : ∀ a, house (φ (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house (φ (g a k)) ≤ Bh) :
    ∀ m a k, house (φ (GI D ωI g m a k)) ≤ (hD + Rh) ^ m * Bh := by
  classical
  intro m
  induction m with
  | zero =>
    intro a k
    rw [GI_zero, pow_zero, one_mul]
    exact hgb a k
  | succ m ih =>
    intro a k
    rw [GI_succ, map_add, φ.map_mul, φ.map_mul]
    have h1 : house (φ D * φ (GI D ωI g m a (k + 1))) ≤ hD * ((hD + Rh) ^ m * Bh) :=
      (house_mul_le _ _).trans (mul_le_mul hDb (ih a (k + 1)) (house_nonneg _) hD0)
    have h2 : house (φ (ωI a) * φ (GI D ωI g m a k)) ≤ Rh * ((hD + Rh) ^ m * Bh) :=
      (house_mul_le _ _).trans (mul_le_mul (hRb a) (ih a k) (house_nonneg _) hRh0)
    refine (house_add_le _ _).trans ?_
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring

/-- house of the integral numerator `∑_k (H!/k!) GI_m(k)` -/
theorem house_numer_le (D : R) (ωI : ι → R) (g : ι → ℕ → R) (H : ℕ) (hD Rh Bh : ℝ)
    (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh) (hDb : house (φ D) ≤ hD) (hRb : ∀ a, house (φ (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house (φ (g a k)) ≤ Bh) (m : ℕ) (a : ι) :
    house (φ (∑ k ∈ Finset.range (H + 1),
        ((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k))
      ≤ ((H : ℝ) + 1) * ((H.factorial : ℝ) * ((hD + Rh) ^ m * Bh)) := by
  classical
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hBh0 : 0 ≤ (hD + Rh) ^ m * Bh :=
    (house_nonneg _).trans (house_GI_le φ D ωI g hD Rh Bh hD0 hRh0 hDb hRb hgb m a 0)
  have hterm : ∀ k ∈ Finset.range (H + 1),
      house (φ (((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k))
        ≤ (H.factorial : ℝ) * ((hD + Rh) ^ m * Bh) := by
    intro k _
    rw [φ.map_mul, map_natCast]
    refine (house_natCast_mul_le _ _).trans ?_
    have h1 : ((H.factorial / k.factorial : ℕ) : ℝ) ≤ (H.factorial : ℝ) := by
      exact_mod_cast Nat.div_le_self _ _
    exact mul_le_mul h1 (house_GI_le φ D ωI g hD Rh Bh hD0 hRh0 hDb hRb hgb m a k)
      (house_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_refl _

end ExpAlpha
