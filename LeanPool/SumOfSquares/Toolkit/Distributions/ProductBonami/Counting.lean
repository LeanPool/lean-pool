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

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Basic

/-!
# The diagonal coefficients of the one-coordinate Bonami bound

The coefficient of `v_W²`, `|W| = k`, in the diagonal bound on `M[∏_j (a_j + z b_j)²]`
(`SoS.ProductBonami.diagCoeff`) is
`Γ(2k) E_k + θ Γ(2k + 1) L_k + θ⁻¹ Γ(2k - 1) H_k` (`SoS.ProductBonami.diagCoeff_eq`), with

* `(2k - 1)!! E_k ≤ (2s - 1)^k` (`SoS.ProductBonami.doubleFactorial_mul_evenSum_le`),
* `L_k ≤ s (2s - 1)^k` (`SoS.ProductBonami.oddSumLo_le`),
* `H_k ≤ k (2s - 1)^{k - 1}` (`SoS.ProductBonami.oddSumHi_le`),

for `1 ≤ k ≤ s`. Hence `diagCoeff ≤ c^k` for the weights `Γ_r = ℓ^r` (`r ≠ 1`), `Γ_1 = 0`,
`θ = 1/(sℓ)`, and `c = 2(2s - 1)ℓ²`, `ℓ > 0` (`SoS.ProductBonami.diagCoeff_le`), and for the weights
`Γ_{2k} = μ_{2k} ≤ (2k - 1)!! ℓ^{2k}`, `Γ_{2k+1} = 0`, `θ = 1`, and `c = (2s - 1)ℓ²`
(`SoS.ProductBonami.diagCoeff_le_of_even`).

**Proof.** With `C(2t, t) t! = 2^t (2t - 1)!!`, `C(2t + 1, t) (t + 1)! = 2^t (2t + 1)!!`,
`C(n, t) t! ≤ n^t`, and `(2k - 1)!! ≤ (2t - 1)!! (2k - 1)^{k - t}`, each term is at most a term of a
binomial expansion: `(2k - 1)!! E_k ≤ ∑_t C(k, t) (2(s - k))^t (2k - 1)^{k - t} = (2s - 1)^k`,
`L_k ≤ (s - k) ∑_t C(k, t) (2(s - k))^t`, and `H_k ≤ k ∑_t C(k - 1, t) (2(s - k))^t`.
-/

@[expose] public section

namespace SoS

namespace ProductBonami

open Finset
open scoped Nat

variable {s : ℕ}

/-! ### Factorial arithmetic -/

/-- `4^t = 2^t 2^t`. -/
private theorem four_pow (t : ℕ) : 4 ^ t = 2 ^ t * 2 ^ t := by
  rw [← mul_pow]
  norm_num

/-- The even terms: `(2k - 1)!! C(n, t) 4^t ≤ C(2t, t) (2n)^t (2k - 1)^{k - t}` for `t ≤ k`. -/
private theorem even_term_le (n : ℕ) {t k : ℕ} (htk : t ≤ k) :
    (2 * k - 1)‼ * n.choose t * 4 ^ t ≤
      (2 * t).choose t * (2 * n) ^ t * (2 * k - 1) ^ (k - t) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos t)
  calc (2 * k - 1)‼ * n.choose t * 4 ^ t * t ! = (2 * k - 1)‼ * (n.choose t * t !) * 4 ^ t := by
        ring
    _ ≤ (2 * t - 1)‼ * (2 * k - 1) ^ (k - t) * n ^ t * 4 ^ t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.doubleFactorial_two_mul_sub_one_le htk)
          (Nat.choose_mul_factorial_le n t))
    _ = (2 * t).choose t * t ! * (2 * n) ^ t * (2 * k - 1) ^ (k - t) := by
        rw [Nat.choose_two_mul_mul_factorial, mul_pow, four_pow]
        ring
    _ = _ := by ring

/-- The odd terms with `r = 2k + 1`: `C(n, t + 1) 4^t ≤ C(2t + 1, t) n (2n)^t`. -/
private theorem oddLo_term_le (n t : ℕ) :
    n.choose (t + 1) * 4 ^ t ≤ (2 * t + 1).choose t * n * (2 * n) ^ t := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (t + 1))
  calc n.choose (t + 1) * 4 ^ t * (t + 1)! = n.choose (t + 1) * (t + 1)! * 4 ^ t := by ring
    _ ≤ n ^ (t + 1) * 4 ^ t := Nat.mul_le_mul_right _ (Nat.choose_mul_factorial_le n (t + 1))
    _ ≤ n ^ (t + 1) * 4 ^ t * (2 * t + 1)‼ :=
        Nat.le_mul_of_pos_right _ (Nat.doubleFactorial_pos _)
    _ = (2 * t + 1).choose t * (t + 1)! * n * (2 * n) ^ t := by
        rw [Nat.choose_two_mul_add_one_mul_factorial, mul_pow,
          four_pow]
        ring
    _ = _ := by ring

/-- The odd terms with `r = 2k - 1`: `C(k, t + 1) C(n, t) 4^t ≤ C(2t + 1, t) k C(k - 1, t) (2n)^t`
for `k ≥ 1`. -/
private theorem oddHi_term_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    k.choose (t + 1) * n.choose t * 4 ^ t ≤
      (2 * t + 1).choose t * (k * (k - 1).choose t) * (2 * n) ^ t := by
  have e := Nat.add_one_mul_choose_eq (k - 1) t
  rw [Nat.sub_add_cancel hk] at e
  rw [e]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos t)
  calc k.choose (t + 1) * n.choose t * 4 ^ t * t ! =
        k.choose (t + 1) * (n.choose t * t !) * 4 ^ t := by ring
    _ ≤ k.choose (t + 1) * n ^ t * 4 ^ t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_mul_factorial_le n t))
    _ ≤ k.choose (t + 1) * n ^ t * 4 ^ t * (2 * t + 1)‼ :=
        Nat.le_mul_of_pos_right _ (Nat.doubleFactorial_pos _)
    _ = (2 * t + 1).choose t * (t + 1)! * k.choose (t + 1) * (2 * n) ^ t := by
        rw [Nat.choose_two_mul_add_one_mul_factorial, mul_pow,
          four_pow]
        ring
    _ = _ := by rw [Nat.factorial_succ]; ring

/-! ### The parts of the closed form -/

/-- `(2k - 1)!! E_k ≤ (2s - 1)^k` for `k ≤ s`. -/
theorem doubleFactorial_mul_evenSum_le {k : ℕ} (hk : k ≤ s) :
    ((2 * k - 1)‼ : ℝ) * evenSum s k ≤ (2 * s - 1 : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [evenSum]
  have hterm : ∀ t ∈ range (k + 1), ((2 * k - 1)‼ : ℝ) *
      ((k.choose t : ℝ) * (s - k).choose t * 4 ^ t / (2 * t).choose t) ≤
        (2 * ((s - k : ℕ) : ℝ)) ^ t * ((2 * k - 1 : ℕ) : ℝ) ^ (k - t) * k.choose t := by
    intro t ht
    have hN : ((2 * k - 1)‼ * (s - k).choose t * 4 ^ t : ℝ) ≤
        (2 * t).choose t * (2 * ((s - k : ℕ) : ℝ)) ^ t * ((2 * k - 1 : ℕ) : ℝ) ^ (k - t) := by
      exact_mod_cast even_term_le (s - k) (Nat.lt_succ_iff.1 (mem_range.1 ht))
    have hC : (0 : ℝ) < (2 * t).choose t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hd : ((2 * k - 1)‼ * (s - k).choose t * 4 ^ t : ℝ) / (2 * t).choose t ≤
        (2 * ((s - k : ℕ) : ℝ)) ^ t * ((2 * k - 1 : ℕ) : ℝ) ^ (k - t) := by
      rw [div_le_iff₀ hC]
      linarith
    calc ((2 * k - 1)‼ : ℝ) * ((k.choose t : ℝ) * (s - k).choose t * 4 ^ t / (2 * t).choose t)
        = k.choose t * (((2 * k - 1)‼ * (s - k).choose t * 4 ^ t : ℝ) / (2 * t).choose t) := by
          ring
      _ ≤ k.choose t * ((2 * ((s - k : ℕ) : ℝ)) ^ t * ((2 * k - 1 : ℕ) : ℝ) ^ (k - t)) :=
          mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [evenSum, mul_sum]
  refine (sum_le_sum hterm).trans_eq ?_
  rw [← add_pow, Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
  push_cast
  ring

/-- `L_k ≤ s (2s - 1)^k` for `1 ≤ k ≤ s`. -/
theorem oddSumLo_le {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s) :
    oddSumLo s k ≤ s * (2 * s - 1 : ℝ) ^ k := by
  have hterm : ∀ t ∈ range (k + 1),
      (k.choose t : ℝ) * (s - k).choose (t + 1) * 4 ^ t / (2 * t + 1).choose t ≤
        ((s - k : ℕ) : ℝ) * ((2 * ((s - k : ℕ) : ℝ)) ^ t * 1 ^ (k - t) * k.choose t) := by
    intro t _
    have hN : ((s - k).choose (t + 1) * 4 ^ t : ℝ) ≤
        (2 * t + 1).choose t * ((s - k : ℕ) : ℝ) * (2 * ((s - k : ℕ) : ℝ)) ^ t := by
      exact_mod_cast oddLo_term_le (s - k) t
    have hC : (0 : ℝ) < (2 * t + 1).choose t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hd : ((s - k).choose (t + 1) * 4 ^ t : ℝ) / (2 * t + 1).choose t ≤
        ((s - k : ℕ) : ℝ) * (2 * ((s - k : ℕ) : ℝ)) ^ t := by
      rw [div_le_iff₀ hC]
      linarith
    calc (k.choose t : ℝ) * (s - k).choose (t + 1) * 4 ^ t / (2 * t + 1).choose t
        = k.choose t * (((s - k).choose (t + 1) * 4 ^ t : ℝ) / (2 * t + 1).choose t) := by ring
      _ ≤ k.choose t * (((s - k : ℕ) : ℝ) * (2 * ((s - k : ℕ) : ℝ)) ^ t) :=
          mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [oddSumLo]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, ← add_pow, Nat.cast_sub hk]
  have h1 : (0 : ℝ) ≤ 2 * (s - k) + 1 := by
    have : (k : ℝ) ≤ s := Nat.cast_le.2 hk
    linarith
  have h2 : (2 * ((s : ℝ) - k) + 1) ≤ 2 * s - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
    linarith
  have h3 : (0 : ℝ) ≤ s - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  exact mul_le_mul (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (pow_le_pow_left₀ h1 h2 _)
    (pow_nonneg h1 _) (Nat.cast_nonneg _)

/-- `H_k ≤ k (2s - 1)^{k - 1}` for `1 ≤ k ≤ s`. -/
theorem oddSumHi_le {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s) :
    oddSumHi s k ≤ k * (2 * s - 1 : ℝ) ^ (k - 1) := by
  have hterm : ∀ t ∈ range k,
      (k.choose (t + 1) : ℝ) * (s - k).choose t * 4 ^ t / (2 * t + 1).choose t ≤
        (k : ℝ) * ((2 * ((s - k : ℕ) : ℝ)) ^ t * 1 ^ (k - 1 - t) * (k - 1).choose t) := by
    intro t _
    have hN : (k.choose (t + 1) * (s - k).choose t * 4 ^ t : ℝ) ≤
        (2 * t + 1).choose t * (k * (k - 1).choose t) * (2 * ((s - k : ℕ) : ℝ)) ^ t := by
      exact_mod_cast oddHi_term_le (s - k) hk1 t
    have hC : (0 : ℝ) < (2 * t + 1).choose t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    rw [div_le_iff₀ hC, one_pow, mul_one]
    linarith
  rw [oddSumHi]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, show range k = range (k - 1 + 1) by rw [Nat.sub_add_cancel hk1], ← add_pow,
    Nat.cast_sub hk]
  have h1 : (0 : ℝ) ≤ 2 * (s - k) + 1 := by
    have : (k : ℝ) ≤ s := Nat.cast_le.2 hk
    linarith
  have h2 : (2 * ((s : ℝ) - k) + 1) ≤ 2 * s - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 _) (Nat.cast_nonneg _)

/-! ### The closed form -/

/-- `pairWt` as three pieces, by the relation between `t` and `t'`. -/
private theorem pairWt_eq (Γ : ℕ → ℝ) (θ : ℝ) (i t t' : ℕ) :
    pairWt Γ θ i t t' = (if t' = t then 2 * evenWt Γ i t else 0) +
      (if t' = t + 1 then θ * oddWt Γ i t else 0) +
      (if t' + 1 = t then θ⁻¹ * oddWt Γ i t' else 0) := by
  unfold pairWt slotWt
  split_ifs <;> first | omega | (subst_vars; ring)

/-- `∑_{t' ≤ n} c C(n, t') [t' = a] g(t') = c C(n, a) g(a)`. -/
private theorem sum_mul_choose_mul_ite (n a : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    ∑ t' ∈ range (n + 1), (c * n.choose t') * (if t' = a then g t' else 0) =
      c * (n.choose a * g a) := by
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h; omega)]
    simp

/-- The sum over `t'` in `diagCoeff` for a fixed `t`. -/
private theorem sum_pairWt (Γ : ℕ → ℝ) (θ : ℝ) (n i t : ℕ) (c : ℝ) :
    ∑ t' ∈ range (n + 1), (c * n.choose t') * pairWt Γ θ i t t' =
      c * (n.choose t * (2 * evenWt Γ i t)) + c * (n.choose (t + 1) * (θ * oddWt Γ i t)) +
        if t = 0 then 0 else c * (n.choose (t - 1) * (θ⁻¹ * oddWt Γ i (t - 1))) := by
  simp_rw [pairWt_eq, mul_add, sum_add_distrib, sum_mul_choose_mul_ite]
  congr 1
  rcases t with _ | t
  · simp
  · simp only [add_left_inj, Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right]
    exact sum_mul_choose_mul_ite n t c fun t' ↦ θ⁻¹ * oddWt Γ i t'

/-- The diagonal coefficient in closed form:
`diagCoeff = Γ(2k) E_k + θ Γ(2k + 1) L_k + θ⁻¹ Γ(2k - 1) H_k`. -/
theorem diagCoeff_eq (Γ : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    diagCoeff s Γ θ k = Γ (2 * k) * evenSum s k + θ * Γ (2 * k + 1) * oddSumLo s k +
      θ⁻¹ * Γ (2 * k - 1) * oddSumHi s k := by
  simp_rw [diagCoeff, sum_pairWt, sum_add_distrib]
  rw [sum_range_succ' (fun t ↦ if t = 0 then (0 : ℝ) else _)]
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, add_zero, add_tsub_cancel_right]
  rw [evenSum, oddSumLo, oddSumHi, mul_sum, mul_sum, mul_sum]
  refine congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_
  · refine sum_congr rfl fun t ht ↦ ?_
    have ht' := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [evenWt, show 2 * (k - t) + 2 * t = 2 * k by omega]
    ring
  · refine sum_congr rfl fun t ht ↦ ?_
    have ht' := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [oddWt, show 2 * (k - t) + 2 * t + 1 = 2 * k + 1 by omega]
    ring
  · refine sum_congr rfl fun t ht ↦ ?_
    have ht' := mem_range.1 ht
    rw [oddWt, show 2 * (k - (t + 1)) + 2 * t + 1 = 2 * k - 1 by omega]
    ring

/-! ### The bounds -/

/-- `k + 2 ≤ 2^k` for `k ≥ 2`. -/
private theorem add_two_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- `E_k ≤ (2s - 1)^k` for `k ≤ s`. -/
private theorem evenSum_le {k : ℕ} (hk : k ≤ s) : evenSum s k ≤ (2 * s - 1 : ℝ) ^ k := by
  have h := doubleFactorial_mul_evenSum_le hk
  have h1 : (1 : ℝ) ≤ (2 * k - 1)‼ := Nat.one_le_cast.2 (Nat.doubleFactorial_pos _)
  have h0 : 0 ≤ evenSum s k := sum_nonneg fun t _ ↦ by positivity
  nlinarith

/-- The diagonal coefficients for `|μ_r| ≤ ℓ^r` (`r ≥ 2`) and `μ_1 = 0`: with `Γ_r = ℓ^r`
(`r ≠ 1`), `Γ_1 = 0`, and `θ = 1/(sℓ)`, `diagCoeff ≤ (2(2s - 1)ℓ²)^k` for `k ≤ s`. -/
theorem diagCoeff_le {ℓ : ℝ} (hℓ : 0 < ℓ) (hs : 1 ≤ s) {k : ℕ} (hk : k ≤ s) :
    diagCoeff s (fun r ↦ if r = 1 then 0 else ℓ ^ r) ((s * ℓ)⁻¹) k ≤
      (2 * (2 * s - 1) * ℓ ^ 2) ^ k := by
  rw [diagCoeff_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [evenSum, oddSumHi]
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have hE := evenSum_le hk
  have hL : (s : ℝ)⁻¹ * oddSumLo s k ≤ (2 * s - 1 : ℝ) ^ k := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact oddSumLo_le hk1 hk
  have hQ : 0 < ℓ ^ (2 * k) := by positivity
  have e1 : ((s : ℝ) * ℓ)⁻¹ * ℓ ^ (2 * k + 1) = ℓ ^ (2 * k) * (s : ℝ)⁻¹ := by
    rw [pow_succ]
    field_simp
  have hrhs : (2 * (2 * s - 1) * ℓ ^ 2 : ℝ) ^ k = 2 ^ k * (ℓ ^ (2 * k) * (2 * s - 1) ^ k) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  simp only [show 2 * k ≠ 1 by omega, show 2 * k + 1 ≠ 1 by omega, ite_false]
  rw [e1, hrhs]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp only [show 2 * 1 - 1 = 1 by rfl, ite_true, mul_zero, zero_mul, add_zero, pow_one]
    nlinarith
  have hH := oddSumHi_le hk1 hk
  have hsH : (s : ℝ) * oddSumHi s k ≤ k * (2 * s - 1 : ℝ) ^ k := by
    have h2s : (s : ℝ) ≤ 2 * s - 1 := by linarith
    have hP : (0 : ℝ) ≤ (2 * s - 1) ^ (k - 1) := pow_nonneg (by linarith) _
    calc (s : ℝ) * oddSumHi s k ≤ s * (k * (2 * s - 1 : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ (2 * s - 1) * (k * (2 * s - 1 : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right h2s (by positivity)
      _ = k * (2 * s - 1 : ℝ) ^ k := by
          rw [show k = k - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
          push_cast
          ring
  have h2k : (k : ℝ) + 2 ≤ 2 ^ k := by exact_mod_cast add_two_le_two_pow hk2
  have e2 : ((s : ℝ) * ℓ)⁻¹⁻¹ * ℓ ^ (2 * k - 1) = s * ℓ ^ (2 * k) := by
    rw [inv_inv, show 2 * k = 2 * k - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    ring
  simp only [show 2 * k - 1 ≠ 1 by omega, ite_false]
  rw [e2]
  have hP0 : (0 : ℝ) ≤ (2 * s - 1) ^ k := pow_nonneg (by linarith) _
  calc ℓ ^ (2 * k) * evenSum s k + ℓ ^ (2 * k) * (s : ℝ)⁻¹ * oddSumLo s k +
        s * ℓ ^ (2 * k) * oddSumHi s k
      = ℓ ^ (2 * k) * (evenSum s k + (s : ℝ)⁻¹ * oddSumLo s k + s * oddSumHi s k) := by ring
    _ ≤ ℓ ^ (2 * k) * ((k + 2) * (2 * s - 1 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (by linarith) hQ.le
    _ ≤ ℓ ^ (2 * k) * (2 ^ k * (2 * s - 1 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k hP0) hQ.le
    _ = _ := by ring

/-- The diagonal coefficients for vanishing odd moments and `μ_{2k} ≤ (2k - 1)!! ℓ^{2k}`: with
`Γ_r = μ_r` (`r` even), `Γ_r = 0` (`r` odd), and `θ = 1`, `diagCoeff ≤ ((2s - 1)ℓ²)^k` for
`k ≤ s`. -/
theorem diagCoeff_le_of_even {μ : ℕ → ℝ} {ℓ : ℝ}
    (hμ : ∀ k ≤ s, μ (2 * k) ≤ (2 * k - 1)‼ * ℓ ^ (2 * k)) {k : ℕ} (hk : k ≤ s) :
    diagCoeff s (fun r ↦ if Even r then μ r else 0) 1 k ≤ ((2 * s - 1) * ℓ ^ 2) ^ k := by
  rw [diagCoeff_eq]
  have hodd : (if Even (2 * k - 1) then μ (2 * k - 1) else 0) * oddSumHi s k = 0 := by
    rcases k with _ | k
    · simp [oddSumHi]
    · have hne : ¬Even (2 * (k + 1) - 1) := by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.not_even_iff_odd]
        exact odd_two_mul_add_one k
      simp only [hne, ite_false, zero_mul]
  have hE0 : 0 ≤ evenSum s k := sum_nonneg fun t _ ↦ by positivity
  have hQ : 0 ≤ ℓ ^ (2 * k) := by rw [pow_mul]; positivity
  simp only [even_two_mul, ite_true, Nat.not_even_iff_odd.2 (odd_two_mul_add_one k), ite_false,
    mul_zero, zero_mul, add_zero, inv_one, one_mul]
  rw [hodd, add_zero, mul_pow, ← pow_mul]
  calc μ (2 * k) * evenSum s k ≤ (2 * k - 1)‼ * ℓ ^ (2 * k) * evenSum s k :=
        mul_le_mul_of_nonneg_right (hμ k hk) hE0
    _ = ℓ ^ (2 * k) * ((2 * k - 1)‼ * evenSum s k) := by ring
    _ ≤ ℓ ^ (2 * k) * (2 * s - 1 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (doubleFactorial_mul_evenSum_le hk) hQ
    _ = _ := by ring

end ProductBonami

end SoS
