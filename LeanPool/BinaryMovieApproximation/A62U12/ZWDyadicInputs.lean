/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.UAdaptiveCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Lower probabilities from the actual smoothed/adaptive factorization. The
seam width may grow as eta^-4 and the finest rate as eta^-2. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
/-- Dyadic tolerance `2⁻ᵏ` at counter scale `k`. -/
def d (k : ℕ) := (1/2:ℝ)^k
theorem d_pos (k : ℕ) : 0 < d k := pow_pos (by norm_num) _
theorem d_anti {k l : ℕ} (h : k ≤ l) : d l ≤ d k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem d_one (k : ℕ) : d k ≤ 1 := by simpa [d] using (@d_anti 0 k (Nat.zero_le _))
theorem d_log (k : ℕ) : Real.log (d k) = -(k:ℝ)*Real.log 2 := by
  rw [d,Real.log_pow,one_div,Real.log_inv]; ring
theorem d_add (i j : ℕ) : d (i+j) = d i * d j := pow_add _ _ _
theorem product_floor {n k f : ℕ} (hn : n ≤ f) (p : Fin n → ℝ) (hp : ∀ i, d k ≤ p i) :
    d (k*f) ≤ ∏ i, p i := by
  calc
    _ ≤ d (k*n) := d_anti (Nat.mul_le_mul_left _ hn)
    _ = ∏ _i : Fin n, d k := by simp [d,pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (d_pos _).le) (fun i _ => hp i)

theorem width_control (J C k : ℕ) (hC : 2 * (1 + C) + 1 ≤ 2 ^ k) :
    2*(2^(4*J)+C)*2^(2*J)+1 ≤ 2^(6*J+k) := by
  have h : 1 ≤ 2^(4*J) := Nat.one_le_pow _ _ (by decide)
  have h' : 1 ≤ 2^(2*J) := Nat.one_le_pow _ _ (by decide)
  rw [show 6*J+k = k+(4*J+2*J) by omega,pow_add,pow_add]
  calc
    _ ≤ (2*(1+C)+1)*(2^(4*J)*2^(2*J)) := by nlinarith [Nat.mul_le_mul_right C h,Nat.mul_le_mul h h']
    _ ≤ _ := Nat.mul_le_mul_right _ hC

/-- Exact mixture (delta indicator may be 0 or 1). -/
theorem start_factor_floor (J k N : ℕ) (hN : 0 < N) (hmax : N ≤ 2 ^ (6 * J + k))
    (z : ℝ) (hz : 0 ≤ z) :
    d (10*J+k) ≤ (1-d (4*J))*z + d (4*J)/(N:ℝ) := by
  rw [show 10*J+k = 4*J+(6*J+k) by omega,d_add]
  have hn : (N:ℝ) ≤ (2:ℝ)^(6*J+k) := by exact_mod_cast hmax
  have pp : 0 < (N:ℝ) := by exact_mod_cast hN
  have ld : d (6*J+k) ≤ 1/(N:ℝ) := by
    simp only [d,one_div,inv_pow]; exact inv_anti₀ pp hn
  have a := mul_le_mul_of_nonneg_left ld (d_pos (4*J)).le
  have b := mul_nonneg (sub_nonneg.mpr (d_one (4*J))) hz
  simp only [one_div,←div_eq_mul_inv] at a; linarith
theorem decision_floor (J : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    d (4*J+1) ≤ (1-d (4*J))*z + d (4*J)/2 := by
  rw [d_add]; have h := mul_nonneg (sub_nonneg.mpr (d_one (4*J))) hz
  norm_num [d] at *; linarith

theorem corrected_mark_floor {M : Type*} [Fintype M] (J k : ℕ) (m : M)
    (p g : M → ℝ) (R : M → M → ℝ)
    (pg : ∀ t, d k ≤ p t) (g0 : ∀ t, 0 ≤ g t)
    (r0 : ∀ s t, 0 ≤ R s t) (diag : 1 / 2 ≤ R m m) :
    d (4*J+1+k) ≤ ∑ t, ((1-d (4*J))*g t+d (4*J)*p t)*R t m := by
  have gr (t : M) : 0 ≤ (1-d (4*J))*g t := mul_nonneg (sub_nonneg.mpr (d_one _)) (g0 _)
  have sm (t : M) : d (4*J)*d k ≤ (1-d (4*J))*g t+d (4*J)*p t := by
    linarith only [gr t,mul_le_mul_of_nonneg_left (pg t) (d_pos (4*J)).le]
  have nn := mul_nonneg (d_pos (4*J)).le (d_pos k).le
  have c := Finset.single_le_sum (s:=Finset.univ) (fun t _ => mul_nonneg (nn.trans (sm t))
    (r0 t m)) (Finset.mem_univ m)
  apply le_trans _ c
  rw [d_add,d_add]
  calc
    _ = (d (4*J)*d k)*(1/2) := by simp only [d,pow_one]; ring
    _ ≤ _ := mul_le_mul (sm m) diag (by norm_num) (nn.trans (sm m))

theorem refreshed_floor (J k : ℕ) (old restart : ℝ) (o : 0 ≤ old) (s : d k ≤ restart) :
    d (J+k) ≤ (1-d J)*old + d J*restart := by
  rw [d_add]
  linarith only [mul_nonneg (sub_nonneg.mpr (d_one J)) o,mul_le_mul_of_nonneg_left s (d_pos J).le]

theorem loss_exponents (J k : ℕ) :
    (((10*J+k)*(J+1) + ((4*J+1)*(J+2)+k) + (J+k) : ℕ) : ℝ) ≤
      (25+3*(k:ℝ))*((J:ℝ)+1)^2 := by
  push_cast
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hJ : 0 ≤ (J:ℝ) := by positivity
  nlinarith only [hk,hJ,mul_nonneg hk hJ,mul_nonneg hk (sq_nonneg (J:ℝ)),sq_nonneg (J:ℝ)]
end A62U12.Physical
