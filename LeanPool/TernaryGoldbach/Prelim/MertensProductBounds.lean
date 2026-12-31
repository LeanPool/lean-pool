/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.LambdaMuBounds
public import LeanPool.TernaryGoldbach.Prelim.PNTMertens
public import LeanPool.TernaryGoldbach.Prelim.SmallMertensProd
public import LeanPool.TernaryGoldbach.Prelim.MertensWindow

/-!
# [H, Lemma C.2.2]: `q/φ(q) < e^γ log log r + 2.50637/log log r`

Rosser–Schoenfeld's bound [RS62, Thm. 15], proved here from
* Mertens' second theorem in the form `∑_{d ≤ x} Λ(d)/(d log d) = log log x + γ + E₂Λ(x)` with
  `E₂Λ(x) = E₁Λ(x)/log x − ∫_x^∞ E₁Λ(t)/(t log² t) dt` (ported from PNT+, `Prelim/PNTMertens.lean`);
* `|E₂Λ(x)| ≤ 2D/log x` when `E₁Λ` stays within `D` of `E₁Λ(x)` on `[x, ∞)` (`E2_le_of`), with
  `D(x) = 1443/√x + 13/x + 16/log³x + 8.5·10⁻⁶` for `x ≥ 10¹²`, `log x < 20000` (`E1_var`): the
  Gaussian-smoothed explicit formula with RH up to `10⁸` integrated against `dy/y²`
  (`Prelim/MertensWindow.lean`, window `[1, e²]`, `δ = 8·10⁻⁸`) with the local bound `E1_local` from
    `theta_explicit` at the two ends
  only, so the plateau `ε_pl` of `|θ(n) − n| < n/log³ n + ε_pl(n) n` (`Prelim/ThetaExplicit.lean`)
    is
  not integrated over `[x, ∞)`; beyond `e^{20000}` (where `ε_pl = 0`) summation by parts
    (`E1_diff`);
* `log ∏_{p ≤ x} p/(p−1) ≤ ∑_{d ≤ x} Λ(d)/(d log d) + 3/⌊√x⌋` (the log series);
* hence `∏_{p ≤ x} p/(p−1) < e^γ log θ(x) + 2.50637/log θ(x)` for `x ≥ 10¹²` (`F_large`);
* for `10⁵ ≤ x < 10¹²` the same argument, with `E₂Λ` bounded by the variation of
  `∑ Λ(n)/(n log n) − log log n` (`E2_var`, `E2_le_bin`: summation by parts against `ψ(n) − n` with
  the envelope `cE`, i.e. the tables below `5·10⁷` and `psi_two_sided` above) and the
  θ bounds of `theta_small_two_sided`, `thetaN_sieve`, `thetaN_close_cB` (`F_mid`), and the
  sharper prime-power tail `7/(6⌊√x⌋)` (`logF_le'`); for primes `5 ≤ x ≤ 10⁵` the kernel
  (`Prelim/SmallMertensProd.lean`);
* the exchange argument: `q/φ(q) ≤ ∏_{p ≤ p_k} p/(p−1)` and `p_1 ⋯ p_k ≤ q` for `k = ω(q)`.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Prelim
open TernaryGoldbach.PNTMertens

/-- `|E₂Λ(x)| ≤ 2D/log x` if `E₁Λ` stays within `D` of a constant on `[x, ∞)`. -/
theorem E2_le_of {x c D : ℝ} (hx : 2 ≤ x) (h : ∀ t, x < t → |E₁Λ t - c| ≤ D)
    (h0 : |E₁Λ x - c| ≤ D) : |E₂Λ x| ≤ 2 * D / Real.log x := by
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [E₂Λ.eq hx]
  have hup : ∫ t in Set.Ioi x, E₁Λ t / (t * Real.log t ^ 2) ≤ (c + D) / Real.log x := by
    rw [← integ_div_mul_log_sq (c + D) hx]
    apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
      (integrable_const_div_mul_log_sq (c + D) hx) measurableSet_Ioi
    intro t ht
    have ht' : x < t := ht
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have := (abs_le.1 (h t ht')).2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlo : (c - D) / Real.log x ≤ ∫ t in Set.Ioi x, E₁Λ t / (t * Real.log t ^ 2) := by
    rw [← integ_div_mul_log_sq (c - D) hx]
    apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (c - D) hx)
      (integrable_E₁Λ_div_mul_log_sq hx) measurableSet_Ioi
    intro t ht
    have ht' : x < t := ht
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have := (abs_le.1 (h t ht')).1
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1 : E₁Λ x / Real.log x ≤ (c + D) / Real.log x :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.1 h0).2]) hl.le
  have h2 : (c - D) / Real.log x ≤ E₁Λ x / Real.log x :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.1 h0).1]) hl.le
  have e1 : (c + D) / Real.log x - (c - D) / Real.log x = 2 * D / Real.log x := by ring
  rw [abs_le]; constructor <;> linarith

/-- `|ψ(n) − n| ≤ n/log³ n + ε_pl(n) n + 7.04 √n` for `n ≥ 10¹²`. -/
theorem psi_err (hPlatt : PlattGRH) {n : ℕ} (hn : 1000000000000 ≤ n) :
    |psiN n - n| ≤ n / Real.log n ^ 3 + epl n * n + 7.04 * √(n : ℝ) := by
  have h1 := (psi_upper_of hPlatt) hn ((psi_bounds hPlatt) _).1
  have h2 := (abs_lt.1 ((thetaN_large hPlatt) hn)).1
  have h3 := thetaN_le_psiN n
  have h4 := Real.sqrt_nonneg (n : ℝ)
  rw [abs_le]; constructor <;> linarith

/-- `∑_{a < n < b} 1/(n+1) ≤ log b − log(a+1)`. -/
theorem sum_inv_succ_le {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Ioo a b, (1 : ℝ) / (n + 1) ≤ Real.log b - Real.log (a + 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a b with h | h
    · rw [Ioo_succ_insert h, sum_insert (by simp)]
      have ih := ih h
      have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hl := Real.one_sub_inv_le_log_of_pos (x := ((b : ℝ) + 1) / b) (by positivity)
      rw [Real.log_div (by positivity) hb.ne'] at hl
      have e : 1 - (((b : ℝ) + 1) / b)⁻¹ = 1 / (b + 1) := by field_simp; ring
      rw [e] at hl
      push_cast
      linarith
    · have : a = b := by omega
      subst this
      rw [Ioo_self_succ]
      push_cast; simp

/-- The Abel summation term, centred: `|ψ(n)(1/n − 1/(n+1)) − 1/(n+1)| ≤ …`. -/
theorem abel_term_err (hPlatt : PlattGRH) {n : ℕ} (hn : 1000000000000 ≤ n) :
    |psiN n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) - 1 / ((n : ℝ) + 1)| ≤
      1 / ((n + 1) * Real.log n ^ 3) + 7.04 * (1 / (√(n : ℝ) * (n + 1))) + epl n / ((n : ℝ) + 1) :=
        by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have e : psiN n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) - 1 / ((n : ℝ) + 1) =
      (psiN n - n) * (1 / (n * (n + 1))) := by
    push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n * (n + 1)))]
  have h := mul_le_mul_of_nonneg_right ((psi_err hPlatt) hn) (by positivity : (0 : ℝ) ≤ 1 /
      (n * (n + 1)))
  have e2 : ((n : ℝ) / Real.log n ^ 3 + epl n * n + 7.04 * √(n : ℝ)) * (1 / (n * (n + 1))) =
      1 / ((n + 1) * Real.log n ^ 3) + 7.04 * (1 / (√(n : ℝ) * (n + 1))) + epl n / ((n : ℝ) + 1) :=
        by
    have : √(n : ℝ) * (1 / (n * (n + 1))) = 1 / (√(n : ℝ) * (n + 1)) := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, hss]; ring
    have e3 : epl n * n * (1 / (n * (n + 1))) = epl n / ((n : ℝ) + 1) := by field_simp
    rw [add_mul, add_mul, mul_assoc (7.04 : ℝ), this, e3]; field_simp; ring
  linarith

/-- Summation by parts for `E₁Λ(t) − E₁Λ(M)`, `M ≥ 10¹²`, `N = ⌊t⌋`: if the interior error sum
`Σ_{M<n<N} (1/((n+1) log³n) + 7.04/(√n (n+1)) + ε_pl(n)/(n+1)) + ε_pl(N) + ε_pl(M)` is at most `I`,
then `|E₁Λ(t) − E₁Λ(M)| ≤ 3/M + 2(1/log³M + 7.04/√M) + I`. -/
theorem E1_core (hPlatt : PlattGRH)
    {M : ℕ} (hM : 1000000000000 ≤ M) {t : ℝ} (ht : (M : ℝ) ≤ t) {I : ℝ} (hI0 : 0 ≤ I)
    (hI : M < ⌊t⌋₊ → ∑ n ∈ Ioo M ⌊t⌋₊, (1 / ((n + 1) * Real.log n ^ 3) +
      7.04 * (1 / (√(n : ℝ) * (n + 1))) + epl n / ((n : ℝ) + 1)) + epl ⌊t⌋₊ + epl M ≤ I) :
    |E₁Λ t - E₁Λ M| ≤ 3 / M + 2 * (1 / Real.log M ^ 3 + 7.04 / √(M : ℝ)) + I := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hLM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  set N := ⌊t⌋₊ with hN
  have hMN : M ≤ N := Nat.le_floor ht
  have ht0 : 0 < t := lt_of_lt_of_le hM0 ht
  have hNt : (N : ℝ) ≤ t := Nat.floor_le ht0.le
  have htN : t < N + 1 := Nat.lt_floor_add_one t
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hM0 (by exact_mod_cast hMN)
  have hlt1 : Real.log N ≤ Real.log t := Real.log_le_log hN0 hNt
  have hlt2 : Real.log t ≤ Real.log (N + 1) := Real.log_le_log ht0 htN.le
  have hdiff : E₁Λ t - E₁Λ M = ∑ n ∈ Ioc M N, (Λ n : ℝ) * (fun n : ℕ => 1 / (n : ℝ)) n -
      Real.log t + Real.log M := by
    simp only [E₁Λ, Nat.floor_natCast, mul_one_div]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le M) hMN]; ring
  -- `log(M+1) − log M ≤ 1/M`, `log(M+2) − log M ≤ 2/M`
  have hl1 : Real.log (M + 1) - Real.log M ≤ 1 / M := by
    have := Real.log_le_sub_one_of_pos (x := ((M : ℝ) + 1) / M) (by positivity)
    rw [Real.log_div (by positivity) hM0.ne'] at this
    have e : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith
  have hl2 : Real.log (M + 2) - Real.log M ≤ 2 / M := by
    have := Real.log_le_sub_one_of_pos (x := ((M : ℝ) + 2) / M) (by positivity)
    rw [Real.log_div (by positivity) hM0.ne'] at this
    have e : ((M : ℝ) + 2) / M - 1 = 2 / M := by field_simp; ring
    linarith
  have hlogMM : Real.log M ≤ Real.log (M + 1) := Real.log_le_log hM0 (by linarith)
  have hpos : 0 ≤ 1 / Real.log M ^ 3 + 7.04 / √(M : ℝ) := by positivity
  rcases eq_or_lt_of_le hMN with hEq | hlt
  · -- `N = M`
    rw [hdiff, ← hEq, Ioc_self, sum_empty]
    have : Real.log t ≤ Real.log (M + 1) := by rw [hEq]; exact hlt2
    have h3 : Real.log M ≤ Real.log t := by rw [hEq]; exact hlt1
    have h30 : 0 ≤ 3 / (M : ℝ) := by positivity
    rw [abs_le]; constructor
    · have : 1 / (M : ℝ) ≤ 3 / M := div_le_div_of_nonneg_right (by norm_num) hM0.le
      linarith
    · linarith
  -- `M < N`: summation by parts
  rw [hdiff, abel_Ioc _ M N hlt]
  -- interior
  set Sall := ∑ n ∈ Ioo M N, (1 / ((n + 1) * Real.log n ^ 3) + 7.04 * (1 / (√(n : ℝ) * (n + 1))) +
    epl n / ((n : ℝ) + 1)) with hSall
  have hint : |∑ n ∈ Ioo M N, (psiN n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) - 1 / ((n : ℝ) + 1))|
    ≤ Sall :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => abel_term_err hPlatt (n := n)
      (by have := (mem_Ioo.1 hn).1; omega))
  rw [sum_sub_distrib] at hint
  have hH1 := sum_inv_succ_ge hlt
  have hH2 := sum_inv_succ_le hlt
  -- boundary terms
  have heN := psi_err hPlatt (n := N) (by omega)
  have heM := psi_err hPlatt (n := M) hM
  have hbN : |psiN N * (1 / (N : ℝ)) - 1| ≤ 1 / Real.log M ^ 3 + 7.04 / √(M : ℝ) + epl N := by
    have e : psiN N * (1 / (N : ℝ)) - 1 = (psiN N - N) * (1 / (N : ℝ)) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
    have hssN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
    have hLN : Real.log M ≤ Real.log N := Real.log_le_log hM0 (by exact_mod_cast hMN)
    calc |psiN N - N| * (1 / (N : ℝ)) ≤ (N / Real.log N ^ 3 + epl N * N + 7.04 * √(N : ℝ)) * (1 / (N
      : ℝ)) :=
          mul_le_mul_of_nonneg_right heN (by positivity)
      _ = 1 / Real.log N ^ 3 + 7.04 / √(N : ℝ) + epl N := by
          have a : (N : ℝ) / Real.log N ^ 3 * (1 / N) = 1 / Real.log N ^ 3 := by field_simp
          have b : √(N : ℝ) * (1 / N) = 1 / √(N : ℝ) := by
            rw [mul_one_div, div_eq_div_iff hN0.ne' hsN.ne', one_mul, hssN]
          have c : epl N * N * (1 / (N : ℝ)) = epl N := by field_simp
          rw [add_mul, add_mul, a, mul_assoc (7.04 : ℝ), b, c]; ring
      _ ≤ 1 / Real.log M ^ 3 + 7.04 / √(M : ℝ) + epl N := by
          gcongr
  have hbM : |psiN M * (1 / ((M + 1 : ℕ) : ℝ)) - (1 - 1 / ((M : ℝ) + 1))| ≤
      1 / Real.log M ^ 3 + 7.04 / √(M : ℝ) + epl M := by
    have e : psiN M * (1 / ((M + 1 : ℕ) : ℝ)) - (1 - 1 / ((M : ℝ) + 1)) =
        (psiN M - M) * (1 / ((M : ℝ) + 1)) := by push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1))]
    have hssM : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt hM0.le
    have hepM := mul_nonneg (epl_nonneg (M : ℝ)) hM0.le
    calc |psiN M - M| * (1 / ((M : ℝ) + 1)) ≤
          (M / Real.log M ^ 3 + epl M * M + 7.04 * √(M : ℝ)) * (1 / (M : ℝ)) := by
          apply mul_le_mul heM (div_le_div_of_nonneg_left (by norm_num) hM0 (by linarith))
            (by positivity) (by positivity)
      _ = 1 / Real.log M ^ 3 + 7.04 / √(M : ℝ) + epl M := by
          have a : (M : ℝ) / Real.log M ^ 3 * (1 / M) = 1 / Real.log M ^ 3 := by field_simp
          have b : √(M : ℝ) * (1 / M) = 1 / √(M : ℝ) := by
            rw [mul_one_div, div_eq_div_iff hM0.ne' hsM.ne', one_mul, hssM]
          have c : epl M * M * (1 / (M : ℝ)) = epl M := by field_simp
          rw [add_mul, add_mul, a, mul_assoc (7.04 : ℝ), b, c]; ring
  have hM1 : 1 / ((M : ℝ) + 1) ≤ 1 / M := div_le_div_of_nonneg_left (by norm_num) hM0 (by linarith)
  have hM1' : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
  have hlN : Real.log (N + 1) - Real.log t ≥ 0 := by linarith
  have hP := hI hlt
  rw [abs_le] at hint hbN hbM ⊢
  have e3 : (3 : ℝ) / M = 1 / M + 2 / M := by ring
  constructor <;> linarith [hint.1, hint.2, hbN.1, hbN.2, hbM.1, hbM.2]


/-- `E₁Λ` varies by at most `D(M)` on `[M, ∞)` once `log M ≥ 20000` (no plateau term). -/
theorem E1_diff (hPlatt : PlattGRH)
    {M : ℕ} (hM : 1000000000000 ≤ M) (hL : 20000 ≤ Real.log M) {t : ℝ} (ht : (M : ℝ) ≤
  t) :
    |E₁Λ t - E₁Λ M| ≤ 3 / M + 2 * (1 / Real.log M ^ 3 + 7.04 / √(M : ℝ)) +
      (2 / Real.log M ^ 2 + 14.08 / √(M : ℝ)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hLM : 0 < Real.log M := by linarith
  refine (E1_core hPlatt) hM ht (by positivity) fun hlt => ?_
  set N := ⌊t⌋₊
  have hNt : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast hlt.le
  have hz : ∀ n : ℕ, M ≤ n → epl n = 0 := fun n hn =>
    epl_eq_zero (hL.trans (Real.log_le_log hM0 (by exact_mod_cast hn)))
  rw [hz N hlt.le, hz M le_rfl, sum_congr rfl fun n hn => by rw [hz n (mem_Ioo.1 hn).1.le, zero_div,
    add_zero], sum_add_distrib, ← mul_sum]
  have hlogMM : Real.log M ≤ Real.log (M + 1) := Real.log_le_log hM0 (by linarith)
  have h1 := sum_inv_log_cube_le (a := M) (by omega) hlt
  have h2 := sum_inv_sqrt_le hlt
  have h1' : 2 / Real.log ((M : ℝ) + 1) ^ 2 ≤ 2 / Real.log M ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLM.le hlogMM 2)
  have h2' : 2 / √((M : ℝ) + 1) ≤ 2 / √(M : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hM0) (Real.sqrt_le_sqrt (by linarith))
  have h3 : 0 ≤ 2 / Real.log (N : ℝ) ^ 2 := by positivity
  have h4 : 0 ≤ 2 / √(N : ℝ) := by positivity
  have e : (14.08 : ℝ) / √(M : ℝ) = 7.04 * (2 / √(M : ℝ)) := by ring
  linarith

/-- The constants of `E1_local`. -/
noncomputable def Aloc (M₀ : ℕ) : ℝ := 3 / M₀ + 2 / Real.log M₀ ^ 3 + 28.16 / √(M₀ : ℝ) + 9.84e-7
/-- The correction bound at the cutoff of the Mertens product estimate. -/
noncomputable def Bloc (M₀ : ℕ) : ℝ := 1 / Real.log M₀ ^ 3 + 4.92e-7

theorem Bloc_nonneg (M₀ : ℕ) : 0 ≤ Bloc M₀ := by
  unfold Bloc; have := Real.log_natCast_nonneg M₀; positivity

theorem Aloc_nonneg (M₀ : ℕ) : 0 ≤ Aloc M₀ := by
  unfold Aloc; have := Real.log_natCast_nonneg M₀; positivity

/-- **The local variation of `E₁Λ`**: `|E₁Λ(t) − E₁Λ(M)| ≤ A + B log(t/M)` for `t ≥ M ≥ M₀ ≥ 10¹²`,
`A = 3/M₀ + 2/log³M₀ + 28.16/√M₀ + 9.84·10⁻⁷`, `B = 1/log³M₀ + 4.92·10⁻⁷`. -/
theorem E1_local (hPlatt : PlattGRH)
    {M₀ M : ℕ} (hM₀ : 1000000000000 ≤ M₀) (hM : M₀ ≤ M) {t : ℝ} (ht : (M : ℝ) ≤ t) :
    |E₁Λ t - E₁Λ M| ≤ Aloc M₀ + Bloc M₀ * Real.log (t / M) := by
  have hM1 : 1000000000000 ≤ M := le_trans hM₀ hM
  have hM₀0 : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMM : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
  have hL₀ : 0 < Real.log M₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < M₀))
  have hLL : Real.log M₀ ≤ Real.log M := Real.log_le_log hM₀0 hMM
  have ht0 : 0 < t := lt_of_lt_of_le hM0 ht
  have hlt0 : 0 ≤ Real.log (t / M) := Real.log_nonneg ((one_le_div hM0).2 ht)
  set B := 1 / Real.log M ^ 3 + 4.92e-7 with hB
  have hcore := (E1_core hPlatt) hM1 ht (I := B * Real.log (t / M) + 14.08 / √(M : ℝ) + 9.84e-7)
    (by positivity) fun hlt => ?_
  · -- monotonicity in `M`
    have hc1 : 1 / Real.log M ^ 3 ≤ 1 / Real.log M₀ ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hL₀.le hLL 3)
    have hc2 : 1 / √(M : ℝ) ≤ 1 / √(M₀ : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hM₀0) (Real.sqrt_le_sqrt hMM)
    have hc3 : 3 / (M : ℝ) ≤ 3 / M₀ := div_le_div_of_nonneg_left (by norm_num) hM₀0 hMM
    have hc4 : B * Real.log (t / M) ≤ Bloc M₀ * Real.log (t / M) :=
      mul_le_mul_of_nonneg_right (by rw [hB, Bloc]; linarith) hlt0
    refine hcore.trans ?_
    rw [Aloc]
    have e1 : (7.04 : ℝ) / √(M : ℝ) = 7.04 * (1 / √(M : ℝ)) := by ring
    have e2 : (14.08 : ℝ) / √(M : ℝ) = 14.08 * (1 / √(M : ℝ)) := by ring
    have e3 : (28.16 : ℝ) / √(M₀ : ℝ) = 28.16 * (1 / √(M₀ : ℝ)) := by ring
    have e4 : (2 : ℝ) / Real.log M₀ ^ 3 = 2 * (1 / Real.log M₀ ^ 3) := by ring
    rw [e1, e2, e3, e4]
    nlinarith
  · set N := ⌊t⌋₊
    have hNt : (N : ℝ) ≤ t := Nat.floor_le ht0.le
    have hL : 0 < Real.log M := lt_of_lt_of_le hL₀ hLL
    have hS : ∀ n ∈ Ioo M N, 1 / ((n + 1) * Real.log n ^ 3) + 7.04 * (1 / (√(n : ℝ) * (n + 1))) +
        epl n / ((n : ℝ) + 1) ≤ B * (1 / ((n : ℝ) + 1)) + 7.04 * (1 / (√(n : ℝ) * (n + 1))) := by
      intro n hn
      have hn' : (M : ℝ) ≤ n := by exact_mod_cast (mem_Ioo.1 hn).1.le
      have hln : Real.log M ≤ Real.log n := Real.log_le_log hM0 hn'
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have h1 : 1 / (((n : ℝ) + 1) * Real.log n ^ 3) ≤ 1 / Real.log M ^ 3 * (1 / ((n : ℝ) + 1)) :=
        by
        rw [one_div_mul_one_div, mul_comm (Real.log M ^ 3)]
        exact one_div_le_one_div_of_le (mul_pos hn1 (pow_pos hL 3))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hln 3) hn1.le)
      have h2 : epl n / ((n : ℝ) + 1) ≤ 4.92e-7 * (1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (epl_le _) (by positivity)
      rw [hB]; nlinarith
    have hsum := sum_le_sum hS
    have hR : ∑ n ∈ Ioo M N, (B * (1 / ((n : ℝ) + 1)) + 7.04 * (1 / (√(n : ℝ) * (n + 1)))) =
        B * ∑ n ∈ Ioo M N, (1 / ((n : ℝ) + 1)) + 7.04 * ∑ n ∈ Ioo M N, (1 / (√(n : ℝ) * (n + 1))) :=
          by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hH := sum_inv_succ_le hlt
    have hlogt : Real.log N - Real.log ((M : ℝ) + 1) ≤ Real.log (t / M) := by
      rw [Real.log_div ht0.ne' hM0.ne']
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N) hNt
      have := Real.log_le_log hM0 (by linarith : (M : ℝ) ≤ M + 1)
      linarith
    have h2 := sum_inv_sqrt_le hlt
    have h2' : 2 / √((M : ℝ) + 1) ≤ 2 / √(M : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hM0) (Real.sqrt_le_sqrt (by
        linarith))
    have h4 : 0 ≤ 2 / √(N : ℝ) := by positivity
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hBH : B * ∑ n ∈ Ioo M N, (1 : ℝ) / (n + 1) ≤ B * Real.log (t / M) :=
      mul_le_mul_of_nonneg_left (hH.trans hlogt) hB0
    have he1 := epl_le (N : ℝ); have he2 := epl_le (M : ℝ)
    have e : (14.08 : ℝ) / √(M : ℝ) = 7.04 * (2 / √(M : ℝ)) := by ring
    linarith

/-! ### `E₁Λ` over long ranges: the smoothed explicit formula at `a = 2`, `b = 0`, `δ = 8·10⁻⁸`

`E1_window` and `edge_le` (`Prelim/MertensWindow.lean`) with RH up to `H = 10⁸` (`rh_upto_1e8`) and
`ErrGH 2 0 (8·10⁻⁸) 10⁸ y ≤ 4247 √y + 3·10⁻¹³ y` (the zeros above `10⁸` are damped by the Gaussian
factor `e^{−δ²γ²/2} ≤ e^{−32}`) and `E1_local` at both ends. -/

theorem one_e12_le {x : ℕ} (hx : 10 ^ 12 ≤ x) : (1e12 : ℝ) ≤ x := by
  have h : ((10 ^ 12 : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.2 hx
  calc (1e12 : ℝ) = ((10 ^ 12 : ℕ) : ℝ) := by norm_num
    _ ≤ x := h

theorem exp_neg64_le : Real.exp (-64) ≤ 1.7e-28 := by
  have h := Explicit.exp_neg32_le
  have e : Real.exp (-64) = Real.exp (-32) * Real.exp (-32) := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos (-32)]

theorem exp_two_le : Real.exp 2 ≤ 7.3891 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

theorem exp_two_ge : 7.389 ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

theorem exp_three_le : Real.exp 3 ≤ 20.0856 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  have h1 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 := by nlinarith
  nlinarith

theorem LineB2_win_le : Explicit.LineB2H 2 0 8e-8 1e8 ≤ 4246.5 := by
  unfold Explicit.LineB2H
  have he1 : Real.exp ((8e-8 : ℝ) ^ 2 / 2) ≤ 1.000001 := by
    have h := Explicit.exp_small_le (t := (8e-8 : ℝ) ^ 2 / 2) (by positivity) (by norm_num)
    norm_num at h ⊢; linarith
  have he2 : Real.exp (2 / 2) ≤ 2.7182818286 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num]; exact Real.exp_one_lt_d9.le
  have he3 : Real.exp (0 / 2) = 1 := by simp
  have hsub : Finset.range (Explicit.JlH 6 1e8) ⊆ Finset.range (Explicit.JlH 6 3e10) := by
    refine Finset.range_mono ?_
    unfold Explicit.JlH
    exact Nat.add_le_add_right (Nat.floor_mono (by norm_num)) 1
  have hnn : ∀ m : ℕ, 0 ≤ Real.log (Explicit.BPz2 (((m : ℝ) + 1 / 2) * 6) / 0.355) /
      Real.log (10 / 3.36) * (1 / max (1 / 2 : ℝ) (6 * (m : ℝ))) := fun m => mul_nonneg
    (div_nonneg (Explicit.polyDatum_zeta2.log_pos _).le
      (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le)
    (one_div_nonneg.2 (le_trans (by norm_num) (le_max_left _ _)))
  have hS : ∑ m ∈ Finset.range (Explicit.JlH 6 1e8),
      Real.log (Explicit.BPz2 (((m : ℝ) + 1 / 2) * 6) / 0.355) /
      Real.log (10 / 3.36) * (1 / max (1 / 2 : ℝ) (6 * (m : ℝ))) ≤ 571 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnn m) Explicit.window_sum_le
  have hS0 : 0 ≤ ∑ m ∈ Finset.range (Explicit.JlH 6 1e8),
      Real.log (Explicit.BPz2 (((m : ℝ) + 1 / 2) * 6) / 0.355) /
      Real.log (10 / 3.36) * (1 / max (1 / 2 : ℝ) (6 * (m : ℝ))) :=
    Finset.sum_nonneg fun m _ => hnn m
  rw [he3]
  calc (Real.exp ((8e-8 : ℝ) ^ 2 / 2) * (Real.exp (2 / 2) + 1)) *
        (2 * ∑ m ∈ Finset.range (Explicit.JlH 6 1e8),
          Real.log (Explicit.BPz2 (((m : ℝ) + 1 / 2) * 6) / 0.355) /
          Real.log (10 / 3.36) * (1 / max (1 / 2 : ℝ) (6 * (m : ℝ))))
      ≤ (1.000001 * (2.7182818286 + 1)) * (2 * 571) := by gcongr
    _ ≤ 4246.5 := by norm_num

theorem TailB_win_le : Explicit.TailBH 2 8e-8 1e8 ≤ 3e-13 := by
  unfold Explicit.TailBH Explicit.EBg Explicit.rhoG
  set t : ℝ := 4.4 * (8e-8 : ℝ) ^ 2 * 1e8 with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1r : t / (1 + t) ≤ 1 - Real.exp (-t) := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_neg]
    have hp : 0 < Real.exp t := Real.exp_pos t
    rw [div_le_iff₀ (by linarith), sub_mul, one_mul, inv_mul_eq_div]
    have : (1 + t) / Real.exp t ≤ 1 := by rw [div_le_one hp]; linarith
    linarith
  have htv : (2.815e-6 : ℝ) ≤ t / (1 + t) := by
    rw [le_div_iff₀ (by linarith), ht]; norm_num
  have hr : (2.815e-6 : ℝ) ≤ 1 - Real.exp (-t) := htv.trans h1r
  have hr0 : 0 < 1 - Real.exp (-t) := lt_of_lt_of_le (by norm_num) hr
  have he : Real.exp ((8e-8 : ℝ) ^ 2 / 2 + |(2 : ℝ)|) ≤ 7.3892 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_add]
    have h := Explicit.exp_small_le (t := (8e-8 : ℝ) ^ 2 / 2) (by positivity) (by norm_num)
    have h2 := exp_two_le
    have h3 : Real.exp ((8e-8 : ℝ) ^ 2 / 2) ≤ 1.000001 := by norm_num at h ⊢; linarith
    nlinarith [Real.exp_pos 2, Real.exp_pos ((8e-8 : ℝ) ^ 2 / 2)]
  have hg : Real.exp (-((8e-8 : ℝ) ^ 2 * (1e8 : ℝ) ^ 2 / 2)) ≤ 1.3e-14 :=
    le_trans (Real.exp_le_exp.2 (by norm_num)) Explicit.exp_neg32_le
  have hl := Explicit.log_10_3_ge
  have hZ : Explicit.Z3g Explicit.BPz2 1e8 ≤ 210.6 := by
    refine le_trans ?_ Explicit.Z3g_H_le
    unfold Explicit.Z3g
    refine div_le_div_of_nonneg_right (Explicit.polyDatum_zeta2.log_mono ?_)
      (Explicit.log_ratio_pos (by norm_num) (by norm_num)).le
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1e8), abs_of_pos (by norm_num : (0 : ℝ) < 3e10)];
      norm_num
  have hZ0 : 0 ≤ Explicit.Z3g Explicit.BPz2 1e8 :=
    div_nonneg (Explicit.polyDatum_zeta2.log_pos _).le (lt_of_lt_of_le (by norm_num) hl).le
  have hc : Explicit.c3g 10 1e8 ≤ 3.66e-7 := by
    unfold Explicit.c3g
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
    nlinarith
  have hc0 : 0 ≤ Explicit.c3g 10 1e8 := by
    unfold Explicit.c3g; exact div_nonneg (by norm_num) (lt_of_lt_of_le (by norm_num) hl).le
  have hA : 2 * Explicit.Z3g Explicit.BPz2 1e8 / (1 - Real.exp (-t)) ≤ 2 * 210.6 / 2.815e-6 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]; nlinarith
  have hB : 2 * Explicit.c3g 10 1e8 / (1 - Real.exp (-t)) ^ 2 ≤ 2 * 3.66e-7 / (2.815e-6) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2.815e-6 : ℝ) ^ 2 ≤ (1 - Real.exp (-t)) ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
    nlinarith
  have hE : 2 * Real.exp ((8e-8 : ℝ) ^ 2 / 2 + |(2 : ℝ)|) *
      Real.exp (-((8e-8 : ℝ) ^ 2 * (1e8 : ℝ) ^ 2 / 2)) / 1e8 ≤ 2 * 7.3892 * 1.3e-14 / 1e8 := by
    gcongr
  have hS0 : 0 ≤ 2 * Explicit.Z3g Explicit.BPz2 1e8 / (1 - Real.exp (-t)) +
      2 * Explicit.c3g 10 1e8 / (1 - Real.exp (-t)) ^ 2 :=
    add_nonneg (div_nonneg (by linarith) hr0.le) (div_nonneg (by linarith) (by positivity))
  calc 2 * Real.exp ((8e-8 : ℝ) ^ 2 / 2 + |(2 : ℝ)|) *
        Real.exp (-((8e-8 : ℝ) ^ 2 * (1e8 : ℝ) ^ 2 / 2)) / 1e8 *
        (2 * Explicit.Z3g Explicit.BPz2 1e8 / (1 - Real.exp (-t)) +
          2 * Explicit.c3g 10 1e8 / (1 - Real.exp (-t)) ^ 2)
      ≤ (2 * 7.3892 * 1.3e-14 / 1e8) * (2 * 210.6 / 2.815e-6 + 2 * 3.66e-7 / (2.815e-6) ^ 2) :=
        mul_le_mul hE (add_le_add hA hB) hS0 (by norm_num)
    _ ≤ 3e-13 := by norm_num

theorem Vg_win_le {y : ℝ} (hy : 1e12 ≤ y) :
    y ^ (-(1 / 2) : ℝ) * Explicit.Vg 2 0 8e-8 / (2 * Real.pi) ≤ 0.0044 * √y := by
  have hy0 : 0 < y := by linarith
  have hsy : y ^ (-(1 / 2) : ℝ) = 1 / √y := by
    rw [Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, one_div]
  have hS : 1e6 ≤ √y := by rw [Real.le_sqrt (by norm_num) hy0.le]; norm_num; linarith
  have hc1 : 2 / Real.log 2 + 4.8 ≤ 7.6856 := by
    have := Real.log_two_gt_d9
    have : 2 / Real.log 2 ≤ 2 / 0.6931 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have : (2 : ℝ) / 0.6931 ≤ 2.8856 := by norm_num
    linarith
  have hc10 : 0 ≤ 2 / Real.log 2 + 4.8 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hδe : Real.exp ((8e-8 : ℝ) ^ 2 / 8) ≤ 1.000001 := by
    have h := Explicit.exp_small_le (t := (8e-8 : ℝ) ^ 2 / 8) (by positivity) (by norm_num)
    norm_num at h ⊢; linarith
  have hae : Real.exp (-((2 : ℝ) / 2)) ≤ 0.3679 := by
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢; linarith
  have hb : Real.exp (-((0 : ℝ) / 2)) = 1 := by simp
  have hpi : 2.5066 ≤ √(2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have := Real.pi_gt_d6; nlinarith
  unfold Explicit.Vg
  rw [hsy, hb]
  set c₁ := 2 / Real.log 2 + 4.8
  set E := Real.exp ((8e-8 : ℝ) ^ 2 / 8)
  set A := Real.exp (-((2 : ℝ) / 2))
  set P := √(2 * Real.pi) with hP
  have hP2 : P * P = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hpi
  have hsy0 : 0 < √y := lt_of_lt_of_le (by norm_num) hS
  have e : 1 / √y * (c₁ * 82.6 * E * (A + 1) * (P / 8e-8)) / (2 * Real.pi) =
      (c₁ * 82.6 * E * (A + 1) * 1.25e7) * (1 / P) * (1 / √y) := by
    rw [← hP2]; field_simp; ring
  rw [e]
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hA0 : 0 ≤ A := (Real.exp_pos _).le
  have h1 : c₁ * 82.6 * E * (A + 1) * 1.25e7 ≤ 7.6856 * 82.6 * 1.000001 * (0.3679 + 1) * 1.25e7 :=
    by gcongr
  have h2 : 1 / P ≤ 1 / 2.5066 := one_div_le_one_div_of_le (by norm_num) hpi
  have h3 : 1 / √y ≤ √y / 1e12 := by
    rw [div_le_div_iff₀ hsy0 (by norm_num), one_mul, Real.mul_self_sqrt hy0.le]; exact hy
  calc (c₁ * 82.6 * E * (A + 1) * 1.25e7) * (1 / P) * (1 / √y)
      ≤ (7.6856 * 82.6 * 1.000001 * (0.3679 + 1) * 1.25e7) * (1 / 2.5066) * (√y / 1e12) := by gcongr
    _ = (7.6856 * 82.6 * 1.000001 * (0.3679 + 1) * 1.25e7 / 2.5066 / 1e12) * √y := by ring
    _ ≤ 0.0044 * √y := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg y)

theorem ErrG_win_le {y : ℝ} (hy : 1e12 ≤ y) :
    Explicit.ErrGH 2 0 8e-8 1e8 y ≤ 4247 * √y + 3e-13 * y := by
  unfold Explicit.ErrGH
  have h1 := mul_le_mul_of_nonneg_left LineB2_win_le (Real.sqrt_nonneg y)
  have h2 := mul_le_mul_of_nonneg_left TailB_win_le (by linarith : (0 : ℝ) ≤ y)
  have h3 := Vg_win_le hy
  have := Real.sqrt_nonneg y
  linarith

theorem M1_win_ge : 6.389 ≤ Real.exp ((8e-8 : ℝ) ^ 2 / 2) * (Real.exp 2 - 1) := by
  have h1 : 1 ≤ Real.exp ((8e-8 : ℝ) ^ 2 / 2) := Real.one_le_exp (by positivity)
  have h2 := exp_two_ge
  nlinarith

theorem Mg32_win_le :
    Real.exp ((8e-8 : ℝ) ^ 2 * (3 / 2) ^ 2 / 2) * (Real.exp (2 * (3 / 2)) - 1) / (3 / 2) ≤ 12.724 :=
      by
  have h := Explicit.exp_small_le (t := (8e-8 : ℝ) ^ 2 * (3 / 2) ^ 2 / 2) (by positivity) (by
    norm_num)
  have h3 := exp_three_le
  rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num]
  have h4 : Real.exp ((8e-8 : ℝ) ^ 2 * (3 / 2) ^ 2 / 2) ≤ 1.000001 := by norm_num at h ⊢; linarith
  have h30 : 0 ≤ Real.exp 3 - 1 := by have := Real.add_one_le_exp 3; linarith
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [Real.exp_pos ((8e-8 : ℝ) ^ 2 * (3 / 2) ^ 2 / 2)]

/-- **`E₁Λ` over a window**: `|E₁Λ(Y) − E₁Λ(x)| ≤ 1443/√x + 13/x + 16/log³x + 8.4·10⁻⁶` for
`10¹² ≤ x ≤ Y ≤ x e^{20001}` (`E1_window`, `edge_le`, `E1_local`). -/
theorem E1_win_num (hPlatt : PlattGRH) {x : ℕ} (hx : 10 ^ 12 ≤ x) {Y : ℝ} (hY : (x : ℝ) ≤ Y)
    (hlog : Real.log (Y / x) ≤ 20001) :
    |E₁Λ Y - E₁Λ x| ≤ 1443 / √(x : ℝ) + 13 / x + 16 / Real.log x ^ 3 + 8.4e-6 := by
  have hx' : 1000000000000 ≤ x := by norm_num at hx; omega
  have hx1 : (1e12 : ℝ) ≤ x := one_e12_le hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hxfl : x ≤ ⌊Y⌋₊ := Nat.le_floor hY
  have hxfl' : (x : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hxfl
  set M1 := Real.exp ((8e-8 : ℝ) ^ 2 / 2) * (Real.exp 2 - 1) with hM1
  set G := Real.exp ((8e-8 : ℝ) ^ 2 * (3 / 2) ^ 2 / 2) * (Real.exp (2 * (3 / 2)) - 1) / (3 / 2) with
    hG
  have hW := E1_window (a := 2) (b := 0) (δ := 8e-8) (α := 4247) (β := 3e-13) (by norm_num)
    (by norm_num) hx0 hY (by norm_num) fun y hy => by
      have h1 := Explicit.tsum_gsm_leH (a := 2) (b := 0) (δ := 8e-8) (x := y) (H := 1e8) (by
        norm_num)
        (Explicit.rh_upto_1e8 hPlatt) (by norm_num) (by norm_num) le_rfl (by linarith [hy.1])
      exact h1.trans (ErrG_win_le (by linarith [hy.1]))
  rw [Real.exp_zero, ← hM1] at hW
  have hE2 := edge_le (a := 2) (δ := 8e-8) (Y := Y) (A := Aloc x) (B := Bloc x) (by norm_num) (by
    norm_num)
    hY1 (Aloc_nonneg x) (Bloc_nonneg x) fun t ht => (E1_local hPlatt) hx' hxfl ht
  have hE1 := edge_le (a := 2) (δ := 8e-8) (Y := (x : ℝ)) (A := Aloc x) (B := Bloc x) (by norm_num)
    (by norm_num) (by linarith) (Aloc_nonneg x) (Bloc_nonneg x) fun t ht => by
      rw [Nat.floor_natCast] at ht ⊢; exact (E1_local hPlatt) hx' le_rfl ht
  rw [Nat.floor_natCast, ← hM1, ← hG] at hE1
  rw [← hM1, ← hG] at hE2
  have hM1g := M1_win_ge
  have hGl := Mg32_win_le
  rw [← hG] at hGl
  have hM10 : 0 < M1 := by linarith
  have hA0 := Aloc_nonneg x
  have hB0 := Bloc_nonneg x
  have hL27 : (27 : ℝ) ≤ Real.log x := by
    exact_mod_cast nat_le_log (N := (x : ℝ)) (k := 27) (by norm_num; linarith)
  have hsx : (1e6 : ℝ) ≤ √(x : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hx0.le, show (1e6 : ℝ) ^ 2 = 1e12 by norm_num]; exact hx1
  have hBx : Bloc x / ⌊Y⌋₊ ≤ Bloc x / x := div_le_div_of_nonneg_left hB0 hx0 hxfl'
  have hB1 : Bloc x ≤ 1 / 4 := by
    unfold Bloc
    have : 1 / Real.log x ^ 3 ≤ 1 / 27 ^ 3 :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hL27 3)
    norm_num at this ⊢; linarith
  have hlog0 : 0 ≤ Real.log (Y / x) := Real.log_nonneg ((one_le_div hx0).2 hY)
  -- `M₁ |ΔE₁| ≤ M₁ X + Z`
  set D := |E₁Λ Y - E₁Λ x| with hD
  set X := 4 * Aloc x + 2 * (Bloc x / ⌊Y⌋₊) + 2 * (Bloc x / x) with hX
  set Z := 2 * 4247 / √(x : ℝ) + 3e-13 * Real.log (Y / x) + 4 * Bloc x * G + 2 * (21.1 * 8e-8) with
    hZ
  have hG0 : 0 ≤ G := by
    rw [hG]
    have := Real.add_one_le_exp (2 * (3 / 2) : ℝ)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by norm_num)
  have hMZ : M1 * D ≤ M1 * X + Z := by
    have e : M1 * X + Z = 2 * 4247 / √(x : ℝ) + 3e-13 * Real.log (Y / x) +
        ((2 * Aloc x + 2 * Bloc x / ⌊Y⌋₊) * M1 + 2 * Bloc x * G + 21.1 * 8e-8) +
        ((2 * Aloc x + 2 * Bloc x / x) * M1 + 2 * Bloc x * G + 21.1 * 8e-8) := by
      rw [hX, hZ]; ring
    rw [e]; linarith
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB0) hG0
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3e-13) hlog0
    have : 0 ≤ 2 * 4247 / √(x : ℝ) := by positivity
    linarith
  have hDle : D ≤ X + Z * (1000 / 6389) := by
    have h1 : D ≤ (M1 * X + Z) / M1 := by rw [le_div_iff₀ hM10]; linarith
    have e : (M1 * X + Z) / M1 = X + Z / M1 := by field_simp
    have h2 : Z / M1 ≤ Z * (1000 / 6389) := by
      rw [div_le_iff₀ hM10]
      have h6 : (6389 / 1000 : ℝ) ≤ M1 := by norm_num; linarith
      calc Z = Z * (1000 / 6389) * (6389 / 1000) := by ring
        _ ≤ Z * (1000 / 6389) * M1 := mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hZ' : Z ≤ 8494 * (1 / √(x : ℝ)) + 6.0003e-9 + 4 * 12.724 * Bloc x + 3.376e-6 := by
    rw [hZ]
    have : 4 * Bloc x * G ≤ 4 * Bloc x * 12.724 := mul_le_mul_of_nonneg_left hGl (by linarith)
    have : 3e-13 * Real.log (Y / x) ≤ 3e-13 * 20001 := mul_le_mul_of_nonneg_left hlog (by norm_num)
    have e : 2 * 4247 / √(x : ℝ) = 8494 * (1 / √(x : ℝ)) := by ring
    linarith
  have hBq : Bloc x / x ≤ 1 / 4 * (1 / x) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hB1 (by positivity)
  have hXb : X ≤ 4 * Aloc x + 4 * (Bloc x / x) := by rw [hX]; linarith
  refine hDle.trans ?_
  unfold Aloc at hXb
  unfold Bloc at hZ' hXb hBq
  have e3 : (3 : ℝ) / x = 3 * (1 / x) := by ring
  have e4 : (28.16 : ℝ) / √(x : ℝ) = 28.16 * (1 / √(x : ℝ)) := by ring
  have e5 : (2 : ℝ) / Real.log x ^ 3 = 2 * (1 / Real.log x ^ 3) := by ring
  have e6 : (1443 : ℝ) / √(x : ℝ) = 1443 * (1 / √(x : ℝ)) := by ring
  have e7 : (13 : ℝ) / x = 13 * (1 / x) := by ring
  have e8 : (16 : ℝ) / Real.log x ^ 3 = 16 * (1 / Real.log x ^ 3) := by ring
  rw [e3, e4, e5] at hXb
  rw [e6, e7, e8]
  have hp1 : 0 ≤ 1 / √(x : ℝ) := by positivity
  have hp2 : 0 ≤ 1 / (x : ℝ) := by positivity
  have hp3 : 0 ≤ 1 / Real.log x ^ 3 := by positivity
  linarith

/-- `D(x)` in `E1_var`. -/
noncomputable def Dvar (x : ℕ) : ℝ :=
  1443 / √(x : ℝ) + 13 / x + 16 / Real.log x ^ 3 +
    if Real.log x < 20000 then 8.5e-6 else 2 / Real.log x ^ 2

theorem Dvar_nonneg (x : ℕ) : 0 ≤ Dvar x := by
  unfold Dvar
  have := Real.log_natCast_nonneg x
  split_ifs <;> positivity

/-- **`E₁Λ` varies by at most `D(x)` on `[x, ∞)`**, `x ≥ 10¹²`: the window bound `E1_win_num` up to
`T = ⌈e^{20000}⌉`, and `E1_diff` beyond `T` (and for `log x ≥ 20000`). -/
theorem E1_var (hPlatt : PlattGRH)
    {x : ℕ} (hx : 10 ^ 12 ≤ x) {t : ℝ} (ht : (x : ℝ) ≤ t) : |E₁Λ t - E₁Λ x| ≤ Dvar x :=
  by
  have hx' : 1000000000000 ≤ x := by norm_num at hx; omega
  have hx1 : (1e12 : ℝ) ≤ x := one_e12_le hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsx : (1e6 : ℝ) ≤ √(x : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hx0.le, show (1e6 : ℝ) ^ 2 = 1e12 by norm_num]; exact hx1
  have hp1 : 0 ≤ 1 / √(x : ℝ) := by positivity
  have hp2 : 0 ≤ 1 / (x : ℝ) := by positivity
  have hp3 : 0 ≤ 1 / Real.log x ^ 3 := by positivity
  by_cases hL : Real.log x < 20000
  · rw [Dvar, ite_eq_left hL]
    set T : ℕ := ⌈Real.exp 20000⌉₊ with hTdef
    have hT1 : Real.exp 20000 ≤ T := Nat.le_ceil _
    have hT2 : (T : ℝ) ≤ Real.exp 20001 := by
      have h1 : (T : ℝ) < Real.exp 20000 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
      have h2 : Real.exp 20001 = Real.exp 20000 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 := Real.exp_one_gt_d9
      have h4 : 1 ≤ Real.exp 20000 := Real.one_le_exp (by norm_num)
      nlinarith
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (Real.exp_pos _) hT1
    have hTbig : (1e20 : ℝ) ≤ T := by
      have h := Real.pow_div_factorial_le_exp (x := (20000 : ℝ)) (by norm_num) 6
      norm_num [Nat.factorial] at h
      linarith
    have hxT : (x : ℝ) ≤ T := ((Real.log_lt_iff_lt_exp hx0).1 hL).le.trans hT1
    have hlogT : Real.log T ≤ 20001 := (Real.log_le_iff_le_exp hT0).2 hT2
    have hlogT' : 20000 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT1
    have hlogTx : Real.log (T / x) ≤ 20001 := by
      rw [Real.log_div hT0.ne' hx0.ne']; linarith
    have key : 1443 / √(x : ℝ) + 13 / x + 16 / Real.log x ^ 3 + 8.4e-6 + 8e-9 ≤
        1443 / √(x : ℝ) + 13 / x + 16 / Real.log x ^ 3 + 8.5e-6 := by linarith
    rcases le_or_gt t T with htT | htT
    · have hlog : Real.log (t / x) ≤ 20001 := by
        refine le_trans (Real.log_le_log (div_pos (lt_of_lt_of_le hx0 ht) hx0) ?_) hlogTx
        exact div_le_div_of_nonneg_right htT hx0.le
      have := (E1_win_num hPlatt) hx ht hlog
      linarith
    · have h1 := (E1_win_num hPlatt) hx hxT hlogTx
      have hT' : 1000000000000 ≤ T := by
        have : (1000000000000 : ℝ) ≤ T := by linarith
        exact_mod_cast this
      have h2 := (E1_diff hPlatt) hT' hlogT' htT.le
      have hsT : (1e10 : ℝ) ≤ √(T : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hT0.le, show (1e10 : ℝ) ^ 2 = 1e20 by norm_num]; exact hTbig
      have hsT0 : 0 < √(T : ℝ) := by linarith
      have k1 : 3 / (T : ℝ) ≤ 3e-20 := by rw [div_le_iff₀ hT0]; nlinarith
      have k2 : 1 / Real.log T ^ 3 ≤ 1 / 20000 ^ 3 :=
        one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hlogT' 3)
      have k3 : 2 / Real.log T ^ 2 ≤ 2 / 20000 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlogT'
          2)
      have k4 : 7.04 / √(T : ℝ) ≤ 7.04 / 1e10 := div_le_div_of_nonneg_left (by norm_num) (by
        norm_num) hsT
      have k5 : 14.08 / √(T : ℝ) ≤ 14.08 / 1e10 := div_le_div_of_nonneg_left (by norm_num) (by
        norm_num) hsT
      have htri : |E₁Λ t - E₁Λ x| ≤ |E₁Λ t - E₁Λ T| + |E₁Λ T - E₁Λ x| := abs_sub_le _ _ _
      have : 3 / (T : ℝ) + 2 * (1 / Real.log T ^ 3 + 7.04 / √(T : ℝ)) +
          (2 / Real.log T ^ 2 + 14.08 / √(T : ℝ)) ≤ 8e-9 := by
        have : (3e-20 : ℝ) + 2 * (1 / 20000 ^ 3 + 7.04 / 1e10) + (2 / 20000 ^ 2 + 14.08 / 1e10) ≤
          8e-9 := by
          norm_num
        linarith
      linarith
  · rw [Dvar, ite_eq_right hL]
    push Not at hL
    have h := (E1_diff hPlatt) hx' hL ht
    have e1 : (7.04 : ℝ) / √(x : ℝ) = 7.04 * (1 / √(x : ℝ)) := by ring
    have e2 : (14.08 : ℝ) / √(x : ℝ) = 14.08 * (1 / √(x : ℝ)) := by ring
    have e3 : (1443 : ℝ) / √(x : ℝ) = 1443 * (1 / √(x : ℝ)) := by ring
    have e4 : (3 : ℝ) / x = 3 * (1 / x) := by ring
    have e5 : (13 : ℝ) / x = 13 * (1 / x) := by ring
    have e6 : (16 : ℝ) / Real.log x ^ 3 = 16 * (1 / Real.log x ^ 3) := by ring
    rw [e1, e2, e4] at h
    rw [e3, e5, e6]
    linarith

/-- `∑_{a < n ≤ b} 1/(n(n−1)) ≤ 1/a − 1/b`. -/
theorem sum_inv_mul_pred_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / (n * (n - 1)) ≤ 1 / a - 1 / b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have hab' : a ≤ b := by omega
      rw [sum_Ioc_succ_top hab']
      have := ih hab'
      have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have e : (1 : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 1 - 1)) = 1 / b - 1 / (b + 1) := by
        rw [show (b : ℝ) + 1 - 1 = b by ring]; field_simp; ring
      push_cast; rw [e]; linarith
    · have : a = b + 1 := by omega
      subst this; simp

/-- The tail of `−log(1 − 1/p)` beyond the prime powers `≤ x`. -/
theorem neg_log_le (p K : ℕ) (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ ∑ i ∈ range K, (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
      (1 / (p : ℝ)) ^ (K + 1) / (1 - 1 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hp0]; exact_mod_cast (by omega : 1 < p)
  have h := Real.abs_log_sub_add_sum_range_le hy K
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / p)] at h
  have := (abs_le.1 h).1
  linarith

/-- `log ∏_{p ≤ x} p/(p−1) ≤ ∑_{d ≤ x} Λ(d)/(d log d) + 3/⌊√x⌋`. -/
theorem logF_le (x : ℕ) (hx : 4 ≤ x) :
    ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) + 3 / Nat.sqrt x := by
  set P := (Icc 1 x).filter Nat.Prime with hP
  set s := Nat.sqrt x with hs
  have hs1 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
  have hss : s * s ≤ x := Nat.sqrt_le x
  have hss' : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set K : ℕ → ℕ := fun p => Nat.log p x with hK
  -- pointwise
  have hpt : ∀ p ∈ P, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
        (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) := by
    intro p hp
    have hp2 := (mem_filter.1 hp).2.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have e : Real.log ((p : ℝ) / (p - 1)) = -Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Real.log_inv]; congr 1; field_simp
    rw [e]; exact neg_log_le p (K p) hp2
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  -- main part: reindex by prime powers
  have hmain : ∑ p ∈ P, ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) := by
    rw [sum_sigma']
    set S := P.sigma (fun p => range (K p)) with hS
    set f : ℕ → ℝ := fun d => (Λ d : ℝ) / (d * Real.log d) with hf
    set g : (Σ _ : ℕ, ℕ) → ℕ := fun σ => σ.1 ^ (σ.2 + 1) with hg
    have hinj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b := by
      rintro ⟨p, i⟩ h1 ⟨q, j⟩ h2 he
      have hp := (mem_filter.1 (mem_sigma.1 h1).1).2
      have hq := (mem_filter.1 (mem_sigma.1 h2).1).2
      obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq he
      rfl
    have hval : ∀ σ ∈ S, (1 / (σ.1 : ℝ)) ^ (σ.2 + 1) / (σ.2 + 1) = f (g σ) := by
      rintro ⟨p, i⟩ hσ
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp only [hf, hg]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      rw [Real.log_pow, one_div_pow]
      push_cast
      field_simp
    rw [sum_congr rfl hval, ← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨⟨p, i⟩, hσ, rfl⟩ := mem_image.1 hd
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hi := mem_range.1 (mem_sigma.1 hσ).2
      rw [mem_Ioc]
      refine ⟨pow_pos hp.pos _, ?_⟩
      calc p ^ (i + 1) ≤ p ^ (K p) := Nat.pow_le_pow_right hp.pos hi
        _ ≤ x := Nat.pow_log_le_self p (by omega)
    · intro d _ _
      have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
      have : (0 : ℝ) ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      simp only [hf]
      positivity
  -- tail
  have htail : ∑ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤ 3 / s := by
    have hT : ∀ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤
        (if p ≤ s then (2 : ℝ) / x else 1 / ((p : ℝ) * (p - 1))) := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp2 := hpp.two_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have e : (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) =
          1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) := by
        rw [one_div_pow]
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      split_ifs with h
      · -- `p^{K+1} > x`
        have hlt : x < p ^ (K p + 1) := Nat.lt_pow_succ_log_self hpp.one_lt x
        have hlt' : (x : ℝ) < (p : ℝ) ^ (K p + 1) := by exact_mod_cast hlt
        have h2 : (p : ℝ) / (p - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / x * 2 :=
              mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hx0 hlt'.le) h2
                (by positivity) (by positivity)
          _ = 2 / x := by ring
      · have hK1 : 1 ≤ K p := by
          rw [hK]; exact Nat.le_log_of_pow_le hpp.one_lt (by
            have := (mem_Icc.1 (mem_filter.1 hp).1).2; simpa using this)
        have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (K p + 1) := pow_le_pow_right₀ hp1.le (by omega)
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / (p : ℝ) ^ 2 * (p / (p - 1)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                hpow)
                (by have : (0 : ℝ) < p - 1 := by linarith
                    positivity)
          _ = 1 / (p * (p - 1)) := by
              have : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    refine (sum_le_sum hT).trans ?_
    rw [sum_ite]
    have hA : ∑ p ∈ P.filter (fun p => p ≤ s), (2 : ℝ) / x ≤ s * (2 / x) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (P.filter (fun p => p ≤ s)).card ≤ (Icc 1 s).card := by
        apply card_le_card
        intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Icc.2 ⟨(mem_Icc.1 h2.1).1, h1.2⟩
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : (P.filter (fun p => p ≤ s)).card ≤ s)
    have hB : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / (p * (p - 1)) ≤ 1 / s - 1 / x := by
      refine le_trans ?_ (sum_inv_mul_pred_le (a := s) (b := x) (by omega) (by nlinarith))
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Ioc.2 ⟨by omega, (mem_Icc.1 h2.1).2⟩
      · intro n hn _
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega)
        have : (0 : ℝ) ≤ n - 1 := by linarith
        positivity
    have hsx : (s : ℝ) * (2 / x) ≤ 2 / s := by
      have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
      push_cast at this
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hs0]; nlinarith
    have : (0 : ℝ) ≤ 1 / x := by positivity
    have e3 : (3 : ℝ) / s = 2 / s + 1 / s := by ring
    linarith
  linarith

/-- `e^γ < 1.95`. -/
theorem exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 1.95 := by
  have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp (2 / 3) :=
    Real.exp_lt_exp.2 Real.eulerMascheroniConstant_lt_two_thirds
  have h2 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : 0 < Real.exp (2 / 3) := Real.exp_pos _
  have h5 : Real.exp (2 / 3) < 1.95 := by
    by_contra! h
    have : (1.95 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by
      norm_num)
    nlinarith
  linarith

/-- `log x ≤ 19` at `x = 10⁸`, hence `log² x ≤ 0.0361 √x` for `x ≥ 10⁸`. -/
theorem log_sq_le_sqrt {x : ℝ} (hx : 10 ^ 8 ≤ x) : Real.log x ^ 2 ≤ 0.0361 * √x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have he4 : Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 10 ^ 8 := by
    rw [show ((1 / 4 : ℝ)⁻¹) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    have := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 4
      _ ≤ 10 ^ 8 := by norm_num
  have hanti := Real.log_div_self_rpow_antitoneOn (a := 1 / 4) (by norm_num)
    (Set.mem_Ici.2 he4) (Set.mem_Ici.2 (he4.trans hx)) hx
  simp only at hanti
  have h100 : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
    rw [show (10 : ℝ) ^ 8 = 100 ^ 4 by norm_num, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  have hl19 : Real.log (10 ^ 8) ≤ 19 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (10 : ℝ) ^ 8 ≤ 2.7182818283 ^ 19 := by norm_num
      _ ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) this.le 19
      _ = Real.exp 19 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h100] at hanti
  have hq : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hq2 : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]; norm_num
  have hL : Real.log x ≤ 0.19 * x ^ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hq] at hanti
    have h19 : Real.log (10 ^ 8) / 100 ≤ 0.19 := by
      generalize Real.log (10 ^ 8) = c at hl19 ⊢
      linarith
    have : Real.log (10 ^ 8) / 100 * x ^ (1 / 4 : ℝ) ≤ 0.19 * x ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h19 hq.le
    linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc Real.log x ^ 2 ≤ (0.19 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    _ = 0.0361 * √x := by rw [mul_pow, hq2]; norm_num

/-- `log x ≤ 2.8·10⁻⁵ √x` for `x ≥ 10¹²`. -/
theorem log_le_sqrt_small {x : ℝ} (hx : 1e12 ≤ x) : Real.log x ≤ 2.8e-5 * √x := by
  have hx0 : 0 < x := by linarith
  have hs : 1e6 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
  have hs0 : 0 < √x := by linarith
  have hL : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx0.le]; ring
  have h14 : Real.log 1e6 ≤ 14 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Explicit.exp_nat_ge' 14
    norm_num at this ⊢; linarith
  have h1 : Real.log (√x / 1e6) ≤ √x / 1e6 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hs0.ne' (by norm_num)] at h1
  rw [hL]; linarith

/-- **[H, Lemma C.2.2]** for `x ≥ 10¹²`: `∏_{p ≤ x} p/(p−1) < e^γ log θ(x) + 2.50637/log θ(x)`. -/
theorem F_large (hPlatt : PlattGRH) {x : ℕ} (hx : 10 ^ 12 ≤ x) :
    ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) <
      Real.exp Real.eulerMascheroniConstant * Real.log (thetaN x) + 2.50637 / Real.log (thetaN x) :=
        by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxr : (10 : ℝ) ^ 8 ≤ x := by exact_mod_cast (le_trans (by norm_num) hx : 10 ^ 8 ≤ x)
  set L := Real.log x with hLdef
  have hL18 : (18 : ℝ) ≤ L := by
    have := nat_le_log (N := (x : ℝ)) (k := 18) (le_trans (by norm_num) hxr)
    exact_mod_cast this
  have hL0 : 0 < L := by linarith
  set sx := √(x : ℝ) with hsx
  have hsx0 : 0 < sx := Real.sqrt_pos.2 hx0
  have hsx2 : sx * sx = x := Real.mul_self_sqrt hx0.le
  have hsx4 : (10000 : ℝ) ≤ sx := Real.le_sqrt_of_sq_le (by linarith)
  have hL2 : L ^ 2 ≤ 0.0361 * sx := log_sq_le_sqrt hxr
  -- the product as an exponential
  have hFpos : ∀ p ∈ (Icc 1 x).filter Nat.Prime, (0 : ℝ) < (p : ℝ) / (p - 1) := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.one_lt
    exact div_pos (by linarith) (by linarith)
  have hlogF : Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1))) =
      ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) :=
    Real.log_prod (fun p hp => (hFpos p hp).ne')
  -- `log F ≤ log L + γ + η`
  set s := Nat.sqrt x with hs
  have hs0 : (0 : ℝ) < s := by
    have : 1 ≤ s := by rw [hs, Nat.le_sqrt]; omega
    exact_mod_cast this
  have hss : sx < s + 1 := by
    have : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
    have : (x : ℝ) < ((s : ℝ) + 1) * (s + 1) := by exact_mod_cast this
    nlinarith
  set D := Dvar x with hD
  have hD0 : 0 ≤ D := Dvar_nonneg x
  have hE2 : |E₂Λ (x : ℝ)| ≤ 2 * D / L := by
    refine E2_le_of (c := E₁Λ (x : ℝ)) (by linarith) (fun t ht => (E1_var hPlatt) hx ht.le) ?_
    rw [sub_self, abs_zero]; exact hD0
  have hmert := sum_mangoldt_div_log_eq (x : ℝ)
  rw [Nat.floor_natCast] at hmert
  have hlF := logF_le x (by omega)
  set η := 2 * D / L + 3 / s with hη
  have hlogle : Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1))) ≤
      Real.log L + Real.eulerMascheroniConstant + η := by
    rw [hlogF]; linarith [(abs_le.1 hE2).2]
  have hη0 : 0 ≤ η := by
    rw [hη]; exact add_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD0) hL0.le) (by
      positivity)
  -- bounds on the pieces of `η L²`
  have hLsx : L ≤ 0.0021 * sx := by nlinarith only [hL2, hL18, hL0]
  have hLL : (324 : ℝ) ≤ L ^ 2 := by nlinarith only [hL18]
  have hL27 : (27 : ℝ) ≤ L := by
    have hx12 : (1e12 : ℝ) ≤ x := one_e12_le hx
    have := nat_le_log (N := (x : ℝ)) (k := 27) (by norm_num; linarith)
    exact_mod_cast this
  have hLs : L ≤ 2.8e-5 * sx := log_le_sqrt_small (one_e12_le hx)
  have k5 : 3 / (s : ℝ) * L ^ 2 ≤ 0.1084 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; linarith only [hL2, hss, hsx4, hs0]
  have k6 : 1 / L ^ 3 * L ≤ 0.0031 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : L ^ 3 = L * L ^ 2 := by ring
    rw [this]; nlinarith only [hLL, hL0]
  have hDL : 2 * D * L ≤ 0.47 := by
    have t1 : 1443 / sx * L ≤ 1443 * 2.8e-5 := by
      have h : L / sx ≤ 2.8e-5 := by rw [div_le_iff₀ hsx0]; linarith only [hLs]
      calc 1443 / sx * L = 1443 * (L / sx) := by ring
        _ ≤ 1443 * 2.8e-5 := mul_le_mul_of_nonneg_left h (by norm_num)
    have t2 : 13 / (x : ℝ) * L ≤ 0.001 := by
      rw [← hsx2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hLs, hsx4, hsx0]
    have t3 : 16 / L ^ 3 * L ≤ 16 / 729 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h729 : (729 : ℝ) ≤ L ^ 2 := by nlinarith only [hL27]
      have e : L ^ 3 = L * L ^ 2 := by ring
      rw [e]; nlinarith only [h729, hL0]
    have t4 : (if L < 20000 then (8.5e-6 : ℝ) else 2 / L ^ 2) * L ≤ 0.17 := by
      split_ifs with h
      · linarith only [h]
      · push Not at h
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith only [h]
    have e : 2 * D * L = 2 * (1443 / sx * L + 13 / (x : ℝ) * L + 16 / L ^ 3 * L +
        (if L < 20000 then (8.5e-6 : ℝ) else 2 / L ^ 2) * L) := by
      rw [hD]; unfold Dvar; rw [← hLdef, ← hsx]; ring
    rw [e]; linarith only [t1, t2, t3, t4]
  have hηL : η * L ^ 2 ≤ 0.6174 := by
    have e : η * L ^ 2 = 2 * D * L + 3 / (s : ℝ) * L ^ 2 := by
      rw [hη]; field_simp
    rw [e]; linarith only [hDL, k5]
  have hη1 : η ≤ 1 / 2 := by
    have : η * L ^ 2 ≤ 1 / 2 * L ^ 2 := by linarith only [hηL, hLL]
    exact le_of_mul_le_mul_right this (by positivity)
  -- `exp η ≤ 1 + 2η`
  have hexp : Real.exp η ≤ 1 + 2 * η := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < 1 - η := by linarith
    have h4 : Real.exp η * (1 - η) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos η).le; linarith
    by_contra! hc
    have : (1 + 2 * η) * (1 - η) < Real.exp η * (1 - η) := mul_lt_mul_of_pos_right hc h3
    nlinarith only [this, h4, hη0, hη1]
  set G := Real.exp Real.eulerMascheroniConstant with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hG1 := exp_gamma_lt
  have hF : ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) ≤ G * L + 2 * (G * η * L) := by
    have hpos : 0 < ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) := prod_pos hFpos
    rw [← Real.exp_log hpos]
    calc Real.exp (Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)))) ≤
          Real.exp (Real.log L + Real.eulerMascheroniConstant + η) := Real.exp_le_exp.2 hlogle
      _ = L * G * Real.exp η := by rw [Real.exp_add, Real.exp_add, Real.exp_log hL0]
      _ ≤ L * G * (1 + 2 * η) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = G * L + 2 * (G * η * L) := by ring
  -- `θ(x)` bounds
  have hθ := abs_lt.1 (thetaN_large hPlatt (n := x) (by omega))
  set u := 1 / L ^ 3 + epl x with hu
  have hepl0 := epl_nonneg (x : ℝ)
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 5800 := by
    have h1 : 1 / L ^ 3 ≤ 1 / 5832 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) hL18 3
      linarith
    have := epl_le (x : ℝ)
    rw [hu]; linarith
  have hθx : (x : ℝ) / L ^ 3 + epl x * x = x * u := by rw [hu]; ring
  rw [hθx] at hθ
  have hθ0 : 0 < thetaN x := by nlinarith only [hθ.1, hx0, hu1, hu0]
  have hlθ1 : L - 2 * u ≤ Real.log (thetaN x) := by
    have h1 : (x : ℝ) * (1 - u) ≤ thetaN x := by linarith
    have h2 : Real.log ((x : ℝ) * (1 - u)) ≤ Real.log (thetaN x) :=
      Real.log_le_log (by nlinarith only [hx0, hu1, hu0]) h1
    rw [Real.log_mul hx0.ne' (by linarith)] at h2
    have h3 := Real.one_sub_inv_le_log_of_pos (x := 1 - u) (by linarith)
    have h4 : 1 - (1 - u)⁻¹ ≥ -2 * u := by
      have hu' : (1 : ℝ) - u ≠ 0 := by linarith
      rw [ge_iff_le, show 1 - (1 - u)⁻¹ = -(u / (1 - u)) by field_simp; ring]
      have : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hu0, hu1]
      linarith
    linarith
  have hlθ2 : Real.log (thetaN x) ≤ L + u := by
    have h1 : thetaN x ≤ (x : ℝ) * (1 + u) := by linarith
    have h2 := Real.log_le_log hθ0 h1
    rw [Real.log_mul hx0.ne' (by linarith)] at h2
    have h3 := Real.log_le_sub_one_of_pos (x := 1 + u) (by linarith)
    linarith
  have hlθ0 : 0 < Real.log (thetaN x) := by linarith
  have hc : 2.5 / L ≤ 2.50637 / Real.log (thetaN x) := by
    rw [div_le_div_iff₀ hL0 hlθ0]; linarith only [hlθ2, hu1, hL18]
  -- final comparison
  have hGL : G * L - 2 * (G * u) ≤ G * Real.log (thetaN x) := by
    have := mul_le_mul_of_nonneg_left hlθ1 hG0.le
    have e : G * (L - 2 * u) = G * L - 2 * (G * u) := by ring
    linarith
  have key : 2 * (G * η * L) + 2 * (G * u) < 2.5 / L := by
    rw [lt_div_iff₀ hL0]
    have hk : (2 * (G * η * L) + 2 * (G * u)) * L = 2 * (G * (η * L ^ 2)) + 2 * (G * (u * L)) := by
      ring
    have huL : u * L ≤ 0.013 := by
      have := epl_mul_log_le (x : ℝ)
      have e : u * L = 1 / L ^ 3 * L + epl x * L := by rw [hu]; ring
      rw [e]; linarith [k6]
    have a1 : G * (η * L ^ 2) ≤ 1.95 * 0.6174 :=
      mul_le_mul hG1.le hηL (by positivity) (by norm_num)
    have a2 : G * (u * L) ≤ 1.95 * 0.013 :=
      mul_le_mul hG1.le huL (by positivity) (by norm_num)
    rw [hk]; linarith only [a1, a2]
  linarith only [hF, hGL, hc, key]

/-! ### `10⁵ ≤ x < 10¹²`: the variation of `∑ Λ(n)/(n log n) − log log n`

`E₂Λ(M) − E₂Λ(N) = −(∑_{M<n≤N} Λ(n) w(n) − (log log N − log log M))`, `w(n) = 1/(n log n)`; by
summation by parts against `ψ(n) − n` (`E2_var`) the `ψ`-errors at `n` enter with weight
`w(n) − w(n+1) ≈ 1/(n² log n)`. With `|ψ(n) − n| ≤ c(n)√n` (`c = 1` below `10⁶`, `5` up to `5·10⁷`
(`thetaN_sieve`), `cB ≤ 72` up to `10¹⁵`, `cB ≤ 200` up to `10¹⁷`) this gives `|E₂Λ(M)| ≤ 0.003`
  already
at `M = 10⁵`
(`E2_le_bin`). -/

/-- `w(n) = 1/(n log n)`. -/
noncomputable def wl (n : ℕ) : ℝ := 1 / ((n : ℝ) * Real.log n)

theorem wl_nonneg (n : ℕ) : 0 ≤ wl n := by
  unfold wl; have := Real.log_natCast_nonneg n; positivity

theorem wl_diff {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ wl n - wl (n + 1) ∧
      wl n - wl (n + 1) ≤ 1 / (n * ((n : ℝ) + 1)) * (1 / Real.log n + 1 / Real.log n ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hab : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn0 (by linarith)
  have hb : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le ha hab
  have hba : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    have := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at this
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have e : wl n - wl (n + 1) = ((n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) + Real.log ((n : ℝ)
    + 1)) /
      (n * ((n : ℝ) + 1) * Real.log n * Real.log ((n : ℝ) + 1)) := by
    unfold wl; push_cast; field_simp; ring
  rw [e]
  have hnum : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) + Real.log ((n : ℝ) + 1) ≤
      1 + Real.log ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hba hn0.le
    rw [mul_one_div_cancel hn0.ne'] at this; linarith
  constructor
  · apply div_nonneg _ (by positivity)
    have : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log n := by linarith
    positivity
  · rw [div_le_iff₀ (by positivity)]
    have e2 : 1 / (n * ((n : ℝ) + 1)) * (1 / Real.log n + 1 / Real.log n ^ 2) *
        (n * ((n : ℝ) + 1) * Real.log n * Real.log ((n : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / Real.log n := by
      field_simp
    rw [e2]
    have : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log n := by rw [le_div_iff₀ ha]; linarith
    linarith

/-- Summation by parts for the counting function `⌊t⌋`. -/
theorem abel_id (w : ℕ → ℝ) (M N : ℕ) (hMN : M < N) :
    ∑ n ∈ Ioc M N, w n = N * w N - M * w (M + 1) + ∑ n ∈ Ioo M N, (n : ℝ) * (w n - w (n + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge M N with h | h
    · rw [Finset.sum_Ioc_succ_top (by omega), ih h,
        show Ioo M (N + 1) = insert N (Ioo M N) by ext x; simp; omega, sum_insert (by simp)]
      push_cast; ring
    · have hN : N = M := by omega
      subst hN
      have hempty : Ioo N (N + 1) = ∅ := by
        ext x
        simp only [mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [show Ioc N (N + 1) = {N + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega,
        hempty,
        sum_singleton, sum_empty]
      push_cast; ring

theorem wl_le_llog {n : ℕ} (hn : 3 ≤ n) :
    wl n ≤ Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hlm : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by rw [hcast]; linarith)
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have h1 : 1 / (n : ℝ) ≤ Real.log n - Real.log ((n - 1 : ℕ) : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (n : ℝ) / ((n - 1 : ℕ) : ℝ)) (by positivity)
    rw [Real.log_div hn0.ne' hm0.ne', inv_div] at this
    have e : 1 - ((n - 1 : ℕ) : ℝ) / n = 1 / n := by rw [hcast]; field_simp; ring
    linarith
  have h2 : (Real.log n - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log n ≤
      Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
    have := Real.one_sub_inv_le_log_of_pos (x := Real.log n / Real.log ((n - 1 : ℕ) : ℝ)) (by
      positivity)
    rw [Real.log_div hln.ne' hlm.ne', inv_div] at this
    have e : 1 - Real.log ((n - 1 : ℕ) : ℝ) / Real.log n =
        (Real.log n - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log n := by field_simp
    linarith
  have h3 : wl n = (1 / (n : ℝ)) / Real.log n := by unfold wl; field_simp
  rw [h3]
  exact (div_le_div_of_nonneg_right h1 hln.le).trans h2

theorem llog_le_wl {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n) ≤ wl n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hln1 := Real.log_le_log hn0 hle
  have hln1' : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln hln1
  have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
    have := Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at this
    have e : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by push_cast; field_simp; ring
    linarith
  have h2 : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n) ≤
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) / Real.log n := by
    have := Real.log_le_sub_one_of_pos (x := Real.log ((n + 1 : ℕ) : ℝ) / Real.log n) (by
      positivity)
    rw [Real.log_div hln1'.ne' hln.ne'] at this
    have e : Real.log ((n + 1 : ℕ) : ℝ) / Real.log n - 1 =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) / Real.log n := by field_simp
    linarith
  have h3 : wl n = (1 / (n : ℝ)) / Real.log n := by unfold wl; field_simp
  rw [h3]
  exact h2.trans (div_le_div_of_nonneg_right h1 hln.le)

theorem sum_wl_le {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Ioc M N, wl n ≤ Real.log (Real.log N) - Real.log (Real.log M) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge N M with h | h
    · have : N + 1 = M := by omega
      subst this; simp
    · rw [Finset.sum_Ioc_succ_top (by omega)]
      have h1 := ih h
      have h2 := wl_le_llog (n := N + 1) (by omega)
      rw [show N + 1 - 1 = N by omega] at h2
      linarith

theorem sum_wl_ge {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    Real.log (Real.log N) - Real.log (Real.log M) - wl M ≤ ∑ n ∈ Ioc M N, wl n := by
  have key : ∀ k : ℕ, Real.log (Real.log ((M + k + 1 : ℕ) : ℝ)) - Real.log (Real.log ((M + 1 : ℕ) :
    ℝ)) ≤
      ∑ n ∈ Ioc M (M + k), wl n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show M + (k + 1) = M + k + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
      have := llog_le_wl (n := M + k + 1) (by omega)
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  have h1 := key k
  have h2 := llog_le_wl (n := M) hM
  have hpos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
  have hl1 : 0 < Real.log ((M + k : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M +
    k))
  have h3 : Real.log (Real.log ((M + k : ℕ) : ℝ)) ≤ Real.log (Real.log ((M + k + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hl1 (Real.log_le_log hpos (by push_cast; linarith))
  linarith

/-- **The variation lemma**: `|E₂Λ(M) − E₂Λ(N)| ≤ |e(N)| w(N) + |e(M)| w(M+1) + ∑ |e(n)| (w(n) −
  w(n+1)) + w(M)`,
`e(n) = ψ(n) − n`. -/
theorem E2_var {M N : ℕ} (hM : 3 ≤ M) (hMN : M < N) :
    |E₂Λ (M : ℝ) - E₂Λ (N : ℝ)| ≤ |psiN N - N| * wl N + |psiN M - M| * wl (M + 1) +
      ∑ n ∈ Ioo M N, |psiN n - n| * (wl n - wl (n + 1)) + wl M := by
  have hE : E₂Λ (M : ℝ) - E₂Λ (N : ℝ) = -(∑ n ∈ Ioc M N, (Λ n : ℝ) * wl n -
      (Real.log (Real.log N) - Real.log (Real.log M))) := by
    simp only [E₂Λ, Nat.floor_natCast]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le M) hMN.le]
    have : ∀ n ∈ Ioc M N, (Λ n : ℝ) / (n * Real.log n) = (Λ n : ℝ) * wl n := fun n _ => by
      unfold wl; ring
    rw [sum_congr rfl this]; ring
  have hA := abel_Ioc wl M N hMN
  have hI := abel_id wl M N hMN
  have hl := sum_wl_le (by omega : 2 ≤ M) hMN.le
  have hg := sum_wl_ge (by omega : 2 ≤ M) hMN.le
  have hS : |∑ n ∈ Ioo M N, (psiN n - n) * (wl n - wl (n + 1))| ≤
      ∑ n ∈ Ioo M N, |psiN n - n| * (wl n - wl (n + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun n hn => ?_))
    rw [abs_mul, abs_of_nonneg (wl_diff (by have := (mem_Ioo.1 hn).1; omega)).1]
  have hsplit : ∑ n ∈ Ioo M N, psiN n * (wl n - wl (n + 1)) -
      ∑ n ∈ Ioo M N, (n : ℝ) * (wl n - wl (n + 1)) =
      ∑ n ∈ Ioo M N, (psiN n - n) * (wl n - wl (n + 1)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
  have hX := abs_le.1 (le_of_eq (show |(psiN N - N) * wl N| = |psiN N - N| * wl N by
    rw [abs_mul, abs_of_nonneg (wl_nonneg N)]))
  have hY := abs_le.1 (le_of_eq (show |(psiN M - M) * wl (M + 1)| = |psiN M - M| * wl (M + 1) by
    rw [abs_mul, abs_of_nonneg (wl_nonneg (M + 1))]))
  have hZ := abs_le.1 hS
  rw [hE, abs_neg]
  have key : ∑ n ∈ Ioc M N, (Λ n : ℝ) * wl n - (Real.log (Real.log N) - Real.log (Real.log M)) =
      ((psiN N - N) * wl N - (psiN M - M) * wl (M + 1) +
        ∑ n ∈ Ioo M N, (psiN n - n) * (wl n - wl (n + 1))) +
      (∑ n ∈ Ioc M N, wl n - (Real.log (Real.log N) - Real.log (Real.log M))) := by
    rw [hA, ← hsplit, hI]; ring
  rw [key, abs_le]
  constructor <;> linarith [hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2]

/-- `|E₂Λ(10¹⁸)| ≤ 2 D(10¹⁸)/log 10¹⁸` (`E1_var`). -/
theorem E2_1e18 (hPlatt : PlattGRH) : |E₂Λ ((10 ^ 18 : ℕ) : ℝ)| ≤ 0.0000683 := by
  have hN : (2 : ℝ) ≤ ((10 ^ 18 : ℕ) : ℝ) := by norm_num
  have hx : 10 ^ 12 ≤ 10 ^ 18 := by norm_num
  have h := E2_le_of (c := E₁Λ ((10 ^ 18 : ℕ) : ℝ)) hN (fun t ht => (E1_var hPlatt) hx ht.le)
    (by rw [sub_self, abs_zero]; exact Dvar_nonneg _)
  have hL : (41 : ℝ) ≤ Real.log ((10 ^ 18 : ℕ) : ℝ) := by
    exact_mod_cast nat_le_log (N := ((10 ^ 18 : ℕ) : ℝ)) (k := 41) (by norm_num)
  have hL2 : Real.log ((10 ^ 18 : ℕ) : ℝ) < 20000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h42 := Explicit.exp_nat_ge' 42
    have hmono : Real.exp 42 ≤ Real.exp 20000 := Real.exp_le_exp.2 (by norm_num)
    norm_num at h42 ⊢; linarith
  have hs : √(((10 ^ 18 : ℕ) : ℝ)) = 1e9 := by
    rw [show (((10 ^ 18 : ℕ) : ℝ)) = (1e9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine h.trans ?_
  unfold Dvar
  rw [ite_eq_left hL2, hs]
  generalize Real.log ((10 ^ 18 : ℕ) : ℝ) = L at hL ⊢
  have h3 : 16 / L ^ 3 ≤ 16 / 41 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 3)
  have h30 : 0 ≤ 16 / L ^ 3 := by have : 0 < L := by linarith
                                  positivity
  rw [div_le_iff₀ (by linarith)]
  norm_num at h3 ⊢
  nlinarith

/-- The tail `n > 10¹⁷` of the error sum (`psi_err`, `big_sum_le`). -/
theorem tail_sum_le17 (hPlatt : PlattGRH) (M N : ℕ) :
    ∑ n ∈ Ioo M N, (if 10 ^ 17 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤ 0.0002922 := by
  have hterm : ∀ n ∈ Ioo M N, (if 10 ^ 17 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤
      (1 / 39 + 1 / 39 ^ 2) * ((if 10 ^ 17 < n then 1 / ((n + 1) * Real.log n ^ 3) + epl n / ((n :
        ℝ) + 1)
        else 0) + 7.04 * (if 10 ^ 17 < n then 1 / (√(n : ℝ) * (n + 1)) else 0)) := by
    intro n _
    split_ifs with h
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
      have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
      have hL : (39 : ℝ) ≤ Real.log n := by
        have h' : (100000000000000000 : ℝ) < n := by exact_mod_cast h
        exact_mod_cast nat_le_log (N := (n : ℝ)) (k := 39)
          (le_trans (by norm_num : (2.7182818286 : ℝ) ^ 39 ≤ 100000000000000000) h'.le)
      have hw := wl_diff (n := n) (by omega)
      have he := psi_err hPlatt (n := n) (by omega)
      have hk : 1 / Real.log n + 1 / Real.log n ^ 2 ≤ 1 / 39 + 1 / 39 ^ 2 := by
        gcongr
      have hd := hw.2.trans (mul_le_mul_of_nonneg_left hk (by positivity))
      have h1 := mul_le_mul he hd hw.1 (by have := epl_nonneg (n : ℝ); positivity)
      refine h1.trans (le_of_eq ?_)
      have a : (n : ℝ) / Real.log n ^ 3 * (1 / (n * ((n : ℝ) + 1))) = 1 / ((n + 1) * Real.log n ^ 3)
        := by
        field_simp
      have b : epl n * n * (1 / (n * ((n : ℝ) + 1))) = epl n / ((n : ℝ) + 1) := by field_simp
      have c : √(n : ℝ) * (1 / (n * ((n : ℝ) + 1))) = 1 / (√(n : ℝ) * (n + 1)) := by
        rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, hss]; ring
      calc ((n : ℝ) / Real.log n ^ 3 + epl n * n + 7.04 * √(n : ℝ)) *
            (1 / (n * ((n : ℝ) + 1)) * (1 / 39 + 1 / 39 ^ 2))
          = (1 / 39 + 1 / 39 ^ 2) * ((n : ℝ) / Real.log n ^ 3 * (1 / (n * ((n : ℝ) + 1))) +
              epl n * n * (1 / (n * ((n : ℝ) + 1))) +
              7.04 * (√(n : ℝ) * (1 / (n * ((n : ℝ) + 1))))) := by ring
        _ = _ := by rw [a, b, c]
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have h1 := big_sum_le M N
  have h2 := (sum_Ioo_ite_le (fun n => 1 / (√(n : ℝ) * (n + 1))) (fun n => by positivity) (10 ^ 17)
    M N).trans
    (sum_Ioo_inv_sqrt_le (10 ^ 17) N)
  have h3 : 2 / √(((10 ^ 17 : ℕ) : ℝ) + 1) ≤ 0.000000007 := by
    have : (300000000 : ℝ) ≤ √(((10 ^ 17 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    calc
      2 / √(((10 ^ 17 : ℕ) : ℝ) + 1) ≤ 2 / 300000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ ≤ 0.000000007 := by norm_num
  have h4 : 0 ≤ ∑ n ∈ Ioo M N, (if 10 ^ 17 < n then 1 / (√(n : ℝ) * (n + 1)) else 0) :=
    sum_nonneg fun n _ => by split_ifs <;> positivity
  have h5 : 0 ≤ ∑ n ∈ Ioo M N, (if 10 ^ 17 < n then 1 / (((n : ℝ) + 1) * Real.log n ^ 3) +
      epl n / ((n : ℝ) + 1) else 0) := sum_nonneg fun n _ => by
    split_ifs
    · have := epl_nonneg (n : ℝ); have := Real.log_natCast_nonneg n; positivity
    · exact le_rfl
  nlinarith

/-- The tail `n > 10¹⁵` of the error sum: `|ψ(n) − n| ≤ 200√n` up to `10¹⁷` (`psi_two_sided`),
`tail_sum_le17` above. -/
theorem tail_sum_le (hPlatt : PlattGRH) (M N : ℕ) :
    ∑ n ∈ Ioo M N, (if 10 ^ 15 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤ 0.0002926 := by
  have hsplit : ∑ n ∈ Ioo M N, (if 10 ^ 15 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) =
      ∑ n ∈ Ioo M N, (if 10 ^ 15 < n ∧ n ≤ 10 ^ 17 then |psiN n - n| * (wl n - wl (n + 1)) else 0) +
      ∑ n ∈ Ioo M N, (if 10 ^ 17 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h1 : 10 ^ 15 < n
    · by_cases h2 : n ≤ 10 ^ 17
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  set g : ℕ → ℝ := fun n => 1 / (√(n : ℝ) * (n + 1)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  have hmid : ∀ n ∈ Ioo M N,
      (if 10 ^ 15 < n ∧ n ≤ 10 ^ 17 then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤
        200 * (1 / 34 + 1 / 34 ^ 2) * (if 10 ^ 15 < n then g n else 0) := by
    intro n _
    by_cases h : 10 ^ 15 < n ∧ n ≤ 10 ^ 17
    · rw [ite_eq_left h, ite_eq_left h.1]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
      have hL : (34 : ℝ) ≤ Real.log n := by
        have h' : (1000000000000000 : ℝ) < n := by exact_mod_cast h.1
        exact_mod_cast nat_le_log (N := (n : ℝ)) (k := 34)
          (le_trans (by norm_num : (2.7182818286 : ℝ) ^ 34 ≤ 1000000000000000) h'.le)
      have hw := wl_diff (n := n) (by omega)
      have he : |psiN n - n| ≤ 200 * √(n : ℝ) := by
        have hb := psi_two_sided hPlatt (n := n) (by omega) h.2
        have := mul_le_mul_of_nonneg_right (cB_le_200 n) (Real.sqrt_nonneg (n : ℝ))
        unfold psiN; linarith
      have hk : 1 / Real.log n + 1 / Real.log n ^ 2 ≤ 1 / 34 + 1 / 34 ^ 2 := by gcongr
      have hd := hw.2.trans (mul_le_mul_of_nonneg_left hk (by positivity))
      have h1 := mul_le_mul he hd hw.1 (by positivity)
      refine h1.trans (le_of_eq ?_)
      have c : √(n : ℝ) * (1 / (n * ((n : ℝ) + 1))) = g n := by
        simp only [hg]
        rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, hss]; ring
      calc 200 * √(n : ℝ) * (1 / (n * ((n : ℝ) + 1)) * (1 / 34 + 1 / 34 ^ 2))
          = 200 * (1 / 34 + 1 / 34 ^ 2) * (√(n : ℝ) * (1 / (n * ((n : ℝ) + 1)))) := by ring
        _ = _ := by rw [c]
    · rw [ite_eq_right h]
      exact mul_nonneg (by norm_num) (by split_ifs; exacts [hg0 n, le_rfl])
  have hm := sum_le_sum hmid
  rw [← mul_sum] at hm
  have h2 := (sum_Ioo_ite_le g hg0 (10 ^ 15) M N).trans (sum_Ioo_inv_sqrt_le (10 ^ 15) N)
  have h3 : 2 / √(((10 ^ 15 : ℕ) : ℝ) + 1) ≤ 6.4e-8 := by
    have : (31622776 : ℝ) ≤ √(((10 ^ 15 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this).trans (by norm_num)
  have ht := (tail_sum_le17 hPlatt) M N
  rw [hsplit]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3)
    (by norm_num : (0 : ℝ) ≤ 200 * (1 / 34 + 1 / 34 ^ 2))
  have : (200 : ℝ) * (1 / 34 + 1 / 34 ^ 2) * 6.4e-8 ≤ 4e-7 := by norm_num
  linarith

/-- **`|E₂Λ(M)|` for `10⁵ ≤ M < 10¹⁷`**, given `|ψ(n) − n| ≤ c(n)√n` on `[M, 10¹⁵]` with
`c(n) = c₀ + d₁[n ≥ 10⁶] + d₂[n ≥ 5·10⁷] + d₃[n > 10⁸] + d₄[n > 3.2·10¹⁰]`, `L₀ ≤ log M`, `s₀ ≤ √M`.
-/
theorem E2_le_bin (hPlatt : PlattGRH)
    {M : ℕ} (hM : 100000 ≤ M) (hM17 : M < 10 ^ 17) {c₀ d₁ d₂ d₃ d₄ L₀ s₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (hd₄ : 0 ≤ d₄)
    (hc : ∀ n : ℕ, M < n → n ≤ 10 ^ 15 → |psiN n - n| ≤ (c₀ + d₁ * (if 999999 < n then 1 else 0) +
      d₂ * (if 49999999 < n then 1 else 0) + d₃ * (if 10 ^ 8 < n then 1 else 0) +
      d₄ * (if 32000000000 < n then 1 else 0)) * √(n : ℝ))
    (hcM : |psiN M - M| ≤ c₀ * √(M : ℝ))
    (hL₀ : L₀ ≤ Real.log M) (hL₀0 : 0 < L₀) (hs₀ : s₀ ≤ √(M : ℝ)) (hs₀0 : 0 < s₀) :
    |E₂Λ (M : ℝ)| ≤ (1 / L₀ + 1 / L₀ ^ 2) * (c₀ * (2 / s₀) + d₁ * 0.002 + d₂ * 0.00028285 +
      d₃ * 0.0002 + d₄ * 0.0000111804) + c₀ / (s₀ * L₀) + 0.00037 := by
  set N₁ : ℕ := 10 ^ 18 with hN₁
  have hMN : M < N₁ := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hLM : 0 < Real.log M := lt_of_lt_of_le hL₀0 hL₀
  have hvar := E2_var (M := M) (N := N₁) (by omega) hMN
  have hE1 := (E2_1e18 hPlatt)
  -- boundary at `N₁`
  have hbN : |psiN N₁ - N₁| * wl N₁ ≤ 0.00000037 := by
    have he := psi_err hPlatt (n := N₁) (by norm_num)
    have hN0 : (0 : ℝ) < N₁ := by norm_num
    have hL : (41 : ℝ) ≤ Real.log N₁ := by
      exact_mod_cast nat_le_log (N := ((10 ^ 18 : ℕ) : ℝ)) (k := 41) (by norm_num)
    have hs : (1000000000 : ℝ) ≤ √(N₁ : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hss : √(N₁ : ℝ) * √(N₁ : ℝ) = N₁ := Real.mul_self_sqrt hN0.le
    have hw : wl N₁ = 1 / ((N₁ : ℝ) * Real.log N₁) := rfl
    have hep := epl_le (N₁ : ℝ)
    have hep0 := epl_nonneg (N₁ : ℝ)
    have hL0 : 0 < Real.log N₁ := by linarith
    have hs0 : 0 < √(N₁ : ℝ) := by linarith
    have t1 : (N₁ : ℝ) / Real.log N₁ ^ 3 * (1 / ((N₁ : ℝ) * Real.log N₁)) = 1 / Real.log N₁ ^ 4 :=
      by
      field_simp
    have t2 : epl N₁ * N₁ * (1 / ((N₁ : ℝ) * Real.log N₁)) = epl N₁ / Real.log N₁ := by field_simp
    have t3 : 7.04 * √(N₁ : ℝ) * (1 / ((N₁ : ℝ) * Real.log N₁)) = 7.04 / (√(N₁ : ℝ) * Real.log N₁)
      := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination 7.04 * Real.log N₁ * hss
    have h1 := mul_le_mul_of_nonneg_right he (wl_nonneg N₁)
    rw [hw, add_mul, add_mul, t1, t2, t3] at h1
    have a : 1 / Real.log N₁ ^ 4 ≤ 1 / 41 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 4)
    have b : epl N₁ / Real.log N₁ ≤ 4.92e-7 / 41 :=
      div_le_div₀ (by norm_num) hep (by norm_num) hL
    have c : 7.04 / (√(N₁ : ℝ) * Real.log N₁) ≤ 7.04 / (1000000000 * 41) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul hs hL (by norm_num) hs0.le)
    have : (1 : ℝ) / 41 ^ 4 + 4.92e-7 / 41 + 7.04 / (1000000000 * 41) ≤ 0.00000037 := by norm_num
    rw [hw]; linarith
  -- boundary at `M`
  have hbM : |psiN M - M| * wl (M + 1) ≤ c₀ / (s₀ * L₀) := by
    have hw : wl (M + 1) ≤ 1 / ((M : ℝ) * Real.log M) := by
      unfold wl
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast
      exact mul_le_mul (by linarith) (Real.log_le_log hM0 (by linarith)) hLM.le (by positivity)
    have hss : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt hM0.le
    have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
    calc |psiN M - M| * wl (M + 1) ≤ c₀ * √(M : ℝ) * (1 / ((M : ℝ) * Real.log M)) :=
          mul_le_mul hcM hw (wl_nonneg _) (by positivity)
      _ = c₀ / (√(M : ℝ) * Real.log M) := by
          rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination c₀ * Real.log M * hss
      _ ≤ c₀ / (s₀ * L₀) := div_le_div_of_nonneg_left hc₀ (by positivity)
          (mul_le_mul hs₀ hL₀ hL₀0.le (Real.sqrt_nonneg _))
  -- `w(M)`
  have hwM : wl M ≤ 0.00000091 := by
    have hL11 : (11 : ℝ) ≤ Real.log M := by
      exact_mod_cast nat_le_log (N := (M : ℝ)) (k := 11) (by
        have : (100000 : ℝ) ≤ M := by exact_mod_cast hM
        norm_num; linarith)
    unfold wl
    rw [div_le_iff₀ (by positivity)]
    have : (100000 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  -- the interior: split at `10¹⁷`
  have hsplit : ∑ n ∈ Ioo M N₁, |psiN n - n| * (wl n - wl (n + 1)) =
      ∑ n ∈ Ioo M N₁, (if n ≤ 10 ^ 15 then |psiN n - n| * (wl n - wl (n + 1)) else 0) +
      ∑ n ∈ Ioo M N₁, (if 10 ^ 15 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n ≤ 10 ^ 15
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  have htail := (tail_sum_le hPlatt) M N₁
  set κ := 1 / L₀ + 1 / L₀ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set g : ℕ → ℝ := fun n => 1 / (√(n : ℝ) * (n + 1)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  have hmain : ∀ n ∈ Ioo M N₁, (if n ≤ 10 ^ 15 then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤
      κ * (c₀ * g n + d₁ * (if 999999 < n then g n else 0) + d₂ * (if 49999999 < n then g n else 0)
        +
        d₃ * (if 10 ^ 8 < n then g n else 0) + d₄ * (if 32000000000 < n then g n else 0)) := by
    intro n hn
    have hn1 := (mem_Ioo.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
    have hLn : L₀ ≤ Real.log n := hL₀.trans (Real.log_le_log hM0 (by exact_mod_cast hn1.le))
    have hk : 1 / Real.log n + 1 / Real.log n ^ 2 ≤ κ := by
      rw [hκ]; gcongr
    have hw := wl_diff (n := n) (by omega)
    have hd := hw.2.trans (mul_le_mul_of_nonneg_left hk (by positivity))
    have hgn : √(n : ℝ) * (1 / (n * ((n : ℝ) + 1))) = g n := by
      simp only [hg]
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, hss]; ring
    by_cases h17 : n ≤ 10 ^ 15
    · rw [ite_eq_left h17]
      have he := hc n hn1 h17
      have hcpos : 0 ≤ c₀ + d₁ * (if 999999 < n then 1 else 0) + d₂ * (if 49999999 < n then 1 else
        0) +
          d₃ * (if 10 ^ 8 < n then 1 else 0) + d₄ * (if 32000000000 < n then 1 else 0) := by
        split_ifs <;> positivity
      have h1 := mul_le_mul he hd hw.1 (by positivity)
      refine h1.trans (le_of_eq ?_)
      have e : (c₀ + d₁ * (if 999999 < n then 1 else 0) + d₂ * (if 49999999 < n then 1 else 0) +
          d₃ * (if 10 ^ 8 < n then 1 else 0) + d₄ * (if 32000000000 < n then 1 else 0)) * √(n : ℝ) *
          (1 / (n * ((n : ℝ) + 1)) * κ) =
          κ * ((c₀ + d₁ * (if 999999 < n then 1 else 0) + d₂ * (if 49999999 < n then 1 else 0) +
          d₃ * (if 10 ^ 8 < n then 1 else 0) + d₄ * (if 32000000000 < n then 1 else 0)) *
            (√(n : ℝ) * (1 / (n * ((n : ℝ) + 1))))) := by ring
      rw [e, hgn]
      congr 1
      split_ifs <;> ring
    · rw [ite_eq_right h17]
      have := hg0 n
      have : 0 ≤ c₀ * g n + d₁ * (if 999999 < n then g n else 0) + d₂ * (if 49999999 < n then g n
        else 0) +
          d₃ * (if 10 ^ 8 < n then g n else 0) + d₄ * (if 32000000000 < n then g n else 0) := by
        split_ifs <;> positivity
      positivity
  have hsum := sum_le_sum hmain
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ←
    mul_sum,
    ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hA : ∑ n ∈ Ioo M N₁, g n ≤ 2 / s₀ := by
    refine (sum_Ioo_inv_sqrt_le M N₁).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) hs₀0
    exact hs₀.trans (Real.sqrt_le_sqrt (by linarith))
  have hB := (sum_Ioo_ite_le g hg0 999999 M N₁).trans (sum_Ioo_inv_sqrt_le 999999 N₁)
  have hC := (sum_Ioo_ite_le g hg0 49999999 M N₁).trans (sum_Ioo_inv_sqrt_le 49999999 N₁)
  have hD := (sum_Ioo_ite_le g hg0 (10 ^ 8) M N₁).trans (sum_Ioo_inv_sqrt_le (10 ^ 8) N₁)
  have hE := (sum_Ioo_ite_le g hg0 32000000000 M N₁).trans (sum_Ioo_inv_sqrt_le 32000000000 N₁)
  have hB' : 2 / √(((999999 : ℕ) : ℝ) + 1) ≤ 0.002 := by
    have : (1000 : ℝ) ≤ √(((999999 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this).trans (by norm_num)
  have hC' : 2 / √(((49999999 : ℕ) : ℝ) + 1) ≤ 0.00028285 := by
    have : (7071 : ℝ) ≤ √(((49999999 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this).trans (by norm_num)
  have hD' : 2 / √(((10 ^ 8 : ℕ) : ℝ) + 1) ≤ 0.0002 := by
    have : (10000 : ℝ) ≤ √(((10 ^ 8 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this).trans (by norm_num)
  have hE' : 2 / √(((32000000000 : ℕ) : ℝ) + 1) ≤ 0.0000111804 := by
    have : (178885.4 : ℝ) ≤ √(((32000000000 : ℕ) : ℝ) + 1) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this).trans (by norm_num)
  have hint : ∑ n ∈ Ioo M N₁, (if n ≤ 10 ^ 15 then |psiN n - n| * (wl n - wl (n + 1)) else 0) ≤
      κ * (c₀ * (2 / s₀) + d₁ * 0.002 + d₂ * 0.00028285 + d₃ * 0.0002 + d₄ * 0.0000111804) := by
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    have := mul_le_mul_of_nonneg_left hA hc₀
    have := mul_le_mul_of_nonneg_left (hB.trans hB') hd₁
    have := mul_le_mul_of_nonneg_left (hC.trans hC') hd₂
    have := mul_le_mul_of_nonneg_left (hD.trans hD') hd₃
    have := mul_le_mul_of_nonneg_left (hE.trans hE') hd₄
    linarith
  have htri : |E₂Λ (M : ℝ)| ≤ |E₂Λ (M : ℝ) - E₂Λ (N₁ : ℝ)| + |E₂Λ (N₁ : ℝ)| := by
    have := abs_add_le (E₂Λ (M : ℝ) - E₂Λ (N₁ : ℝ)) (E₂Λ (N₁ : ℝ))
    rwa [sub_add_cancel] at this
  rw [hsplit] at hvar
  have : ((10 ^ 18 : ℕ) : ℝ) = (N₁ : ℝ) := rfl
  rw [this] at hE1
  calc |E₂Λ (M : ℝ)| ≤ |E₂Λ (M : ℝ) - E₂Λ (N₁ : ℝ)| + |E₂Λ (N₁ : ℝ)| := htri
    _ ≤ (|psiN N₁ - N₁| * wl N₁ + |psiN M - M| * wl (M + 1) +
          ((∑ n ∈ Ioo M N₁, (if n ≤ 10 ^ 15 then |psiN n - n| * (wl n - wl (n + 1)) else 0)) +
            ∑ n ∈ Ioo M N₁, (if 10 ^ 15 < n then |psiN n - n| * (wl n - wl (n + 1)) else 0)) + wl M)
              +
          0.0000683 := add_le_add hvar hE1
    _ ≤ (0.00000037 + c₀ / (s₀ * L₀) + (κ * (c₀ * (2 / s₀) + d₁ * 0.002 + d₂ * 0.00028285 +
          d₃ * 0.0002 + d₄ * 0.0000111804) + 0.0002926) + 0.00000091) + 0.0000683 := by
        gcongr
    _ ≤ _ := by rw [hκ]; linarith

/-- `−log(1 − y) ≤ ∑_{i<K} y^{i+1}/(i+1) + y^{K+1}/((K+1)(1 − y))` for `y = 1/p`. -/
theorem neg_log_le' (p K : ℕ) (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ ∑ i ∈ range K, (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
      (1 / (p : ℝ)) ^ (K + 1) / ((K + 1) * (1 - 1 / p)) := by
  set y : ℝ := 1 / (p : ℝ) with hy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hp0]; exact_mod_cast (by omega : 1 < p)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |y| < 1 by rwa [abs_of_nonneg hy0])
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add K]
  gcongr
  have hg := (hasSum_geometric_of_lt_one hy0 hy1).mul_left (y ^ (K + 1) / (K + 1))
  have ht := (summable_nat_add_iff K).2 hs.summable
  refine (Summable.tsum_le_tsum (fun i => ?_) ht hg.summable).trans (le_of_eq ?_)
  · have hK : (0 : ℝ) < K + 1 := by positivity
    have hi : (K : ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg i : (0
      : ℝ) ≤ i)]
    rw [show i + K + 1 = (K + 1) + i by ring, pow_add]
    calc y ^ (K + 1) * y ^ i / (((i + K : ℕ) : ℝ) + 1) ≤ y ^ (K + 1) * y ^ i / (K + 1) :=
          div_le_div_of_nonneg_left (by positivity) hK hi
      _ = y ^ (K + 1) / (K + 1) * y ^ i := by ring
  · rw [hg.tsum_eq]; field_simp

/-- **`log ∏_{p ≤ x} p/(p−1) ≤ ∑_{d ≤ x} Λ(d)/(d log d) + 7/(6⌊√x⌋)`**. -/
theorem logF_le' (x : ℕ) (hx : 4 ≤ x) :
    ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) + 7 / (6 * Nat.sqrt x) := by
  set P := (Icc 1 x).filter Nat.Prime with hP
  set s := Nat.sqrt x with hs
  have hs1 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
  have hss : s * s ≤ x := Nat.sqrt_le x
  have hss' : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set K : ℕ → ℕ := fun p => Nat.log p x with hK
  have hpt : ∀ p ∈ P, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
        (1 / (p : ℝ)) ^ (K p + 1) / ((K p + 1) * (1 - 1 / p)) := by
    intro p hp
    have hp2 := (mem_filter.1 hp).2.two_le
    have e : Real.log ((p : ℝ) / (p - 1)) = -Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Real.log_inv]; congr 1; field_simp
    rw [e]; exact neg_log_le' p (K p) hp2
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  -- main part: reindex by prime powers
  have hmain : ∑ p ∈ P, ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) := by
    rw [sum_sigma']
    set S := P.sigma (fun p => range (K p)) with hS
    set f : ℕ → ℝ := fun d => (Λ d : ℝ) / (d * Real.log d) with hf
    set g : (Σ _ : ℕ, ℕ) → ℕ := fun σ => σ.1 ^ (σ.2 + 1) with hg
    have hinj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b := by
      rintro ⟨p, i⟩ h1 ⟨q, j⟩ h2 he
      have hp := (mem_filter.1 (mem_sigma.1 h1).1).2
      have hq := (mem_filter.1 (mem_sigma.1 h2).1).2
      obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq he
      rfl
    have hval : ∀ σ ∈ S, (1 / (σ.1 : ℝ)) ^ (σ.2 + 1) / (σ.2 + 1) = f (g σ) := by
      rintro ⟨p, i⟩ hσ
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp only [hf, hg]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      rw [Real.log_pow, one_div_pow]
      push_cast
      field_simp
    rw [sum_congr rfl hval, ← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨⟨p, i⟩, hσ, rfl⟩ := mem_image.1 hd
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hi := mem_range.1 (mem_sigma.1 hσ).2
      rw [mem_Ioc]
      refine ⟨pow_pos hp.pos _, ?_⟩
      calc p ^ (i + 1) ≤ p ^ (K p) := Nat.pow_le_pow_right hp.pos hi
        _ ≤ x := Nat.pow_log_le_self p (by omega)
    · intro d _ _
      have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
      have : (0 : ℝ) ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      simp only [hf]
      positivity
  have htail : ∑ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / ((K p + 1) * (1 - 1 / p)) ≤ 7 / (6 * s) := by
    have hT : ∀ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / ((K p + 1) * (1 - 1 / p)) ≤
        (if p ≤ s then (2 / 3 : ℝ) / x else 1 / (2 * ((p : ℝ) * (p - 1)))) := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp2 := hpp.two_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have hpx : p ≤ x := (mem_Icc.1 (mem_filter.1 hp).1).2
      have e : (1 / (p : ℝ)) ^ (K p + 1) / ((K p + 1) * (1 - 1 / p)) =
          1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) / (K p + 1) := by
        rw [one_div_pow]
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      have hq0 : (0 : ℝ) ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
      split_ifs with h
      · have hK2 : 2 ≤ K p := by
          rw [hK]; exact Nat.le_log_of_pow_le hpp.one_lt (by nlinarith)
        have hlt : x < p ^ (K p + 1) := Nat.lt_pow_succ_log_self hpp.one_lt x
        have hlt' : (x : ℝ) < (p : ℝ) ^ (K p + 1) := by exact_mod_cast hlt
        have h2 : (p : ℝ) / (p - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        have hK3 : (3 : ℝ) ≤ K p + 1 := by exact_mod_cast (by omega : 3 ≤ K p + 1)
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) / (K p + 1) ≤ 1 / x * 2 / 3 := by
              apply div_le_div₀ (by positivity) _ (by norm_num) hK3
              exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hx0 hlt'.le) h2
                hq0 (by positivity)
          _ = (2 / 3 : ℝ) / x := by ring
      · have hK1 : 1 ≤ K p := by
          rw [hK]; exact Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpx)
        have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (K p + 1) := pow_le_pow_right₀ hp1.le (by omega)
        have hK2 : (2 : ℝ) ≤ K p + 1 := by exact_mod_cast (by omega : 2 ≤ K p + 1)
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) / (K p + 1) ≤ 1 / (p : ℝ) ^ 2 * (p / (p - 1)) /
          2 := by
              apply div_le_div₀ (by positivity) _ (by norm_num) hK2
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow) hq0
          _ = 1 / (2 * ((p : ℝ) * (p - 1))) := by
              have : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    refine (sum_le_sum hT).trans ?_
    rw [sum_ite]
    have hA : ∑ p ∈ P.filter (fun p => p ≤ s), (2 / 3 : ℝ) / x ≤ s * ((2 / 3) / x) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (P.filter (fun p => p ≤ s)).card ≤ (Icc 1 s).card := by
        apply card_le_card
        intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Icc.2 ⟨(mem_Icc.1 h2.1).1, h1.2⟩
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : (P.filter (fun p => p ≤ s)).card ≤ s)
    have hB : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / (2 * ((p : ℝ) * (p - 1))) ≤
        (1 / s - 1 / x) / 2 := by
      have h := sum_inv_mul_pred_le (a := s) (b := x) (by omega) (by nlinarith)
      have e : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / (2 * ((p : ℝ) * (p - 1))) =
          (∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / ((p : ℝ) * (p - 1))) / 2 := by
        rw [sum_div]; exact sum_congr rfl fun p _ => by rw [div_div, mul_comm (2 : ℝ)]
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_trans ?_ h
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Ioc.2 ⟨by omega, (mem_Icc.1 h2.1).2⟩
      · intro n hn _
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega)
        have : (0 : ℝ) ≤ n - 1 := by linarith
        positivity
    have hsx : (s : ℝ) * ((2 / 3) / x) ≤ (2 / 3) / s := by
      have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
      push_cast at this
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hs0]; nlinarith
    have : (0 : ℝ) ≤ 1 / x := by positivity
    have e3 : (7 : ℝ) / (6 * s) = (2 / 3) / s + 1 / s / 2 := by field_simp; ring
    linarith
  linarith

/-- **[RS62, Thm 15] for `x ≥ 10⁵`**, given `|E₂Λ(x)| ≤ E`, `|θ(x) − x| ≤ c_θ √x` and numerical
conditions on `S₀ ≤ ⌊√x⌋` and `L_m ≥ log x`. -/
theorem F_mid_gen {x : ℕ} (hx1 : 100000 ≤ x) {S0 : ℕ} {Lm E cθ : ℝ}
    (hS0 : 316 ≤ S0) (hS : S0 ≤ Nat.sqrt x) (hLm : Real.log x ≤ Lm)
    (hE : |E₂Λ (x : ℝ)| ≤ E) (hθc : |thetaN x - x| ≤ cθ * √(x : ℝ)) (hcθ : 0 ≤ cθ)
    (hc1 : E + 7 / (6 * S0) ≤ 0.0196) (hcu : cθ / S0 ≤ 2.37 / 316)
    (hc2 : 1.95 * (1.02 * ((E + 7 / (6 * S0)) * Lm ^ 2) + 2 * (cθ / S0 * Lm)) < 2.5) :
    ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) <
      Real.exp Real.eulerMascheroniConstant * Real.log (thetaN x) + 2.50637 / Real.log (thetaN x) :=
        by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  set L := Real.log x with hLdef
  have hL11 : (11 : ℝ) ≤ L := by
    have := nat_le_log (N := (x : ℝ)) (k := 11) (by
      have : (100000 : ℝ) ≤ x := by exact_mod_cast hx1
      linarith [show (2.7182818286 : ℝ) ^ 11 ≤ 100000 by norm_num])
    exact_mod_cast this
  have hL0 : 0 < L := by linarith
  set s := Nat.sqrt x with hs
  have hss : s * s ≤ x := Nat.sqrt_le x
  have hS0r : (316 : ℝ) ≤ S0 := by exact_mod_cast hS0
  have hSs : (S0 : ℝ) ≤ s := by exact_mod_cast hS
  have hs0 : (0 : ℝ) < s := by linarith
  set sx := √(x : ℝ) with hsx
  have hsx0 : 0 < sx := Real.sqrt_pos.2 hx0
  have hssx : (s : ℝ) ≤ sx := by
    rw [hsx]; apply Real.le_sqrt_of_sq_le
    have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
    push_cast at this; nlinarith
  have hxS : (S0 : ℝ) ^ 2 ≤ x := by
    have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
    push_cast at this; nlinarith
  -- the product as an exponential
  have hFpos : ∀ p ∈ (Icc 1 x).filter Nat.Prime, (0 : ℝ) < (p : ℝ) / (p - 1) := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.one_lt
    exact div_pos (by linarith) (by linarith)
  have hlogF : Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1))) =
      ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) :=
    Real.log_prod (fun p hp => (hFpos p hp).ne')
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hmert := sum_mangoldt_div_log_eq (x : ℝ)
  rw [Nat.floor_natCast] at hmert
  have hlF := logF_le' x (by omega)
  set δ := 7 / (6 * (s : ℝ)) with hδ
  set η := E + δ with hη
  have hlogle : Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1))) ≤
      Real.log L + Real.eulerMascheroniConstant + η := by
    rw [hlogF]; linarith [(abs_le.1 hE).2]
  have hδ0 : 0 ≤ δ := by positivity
  have hδS : δ ≤ 7 / (6 * S0) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
    linarith)
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 0.0196 := by linarith
  -- `η L² ≤ (E + 7/(6 S₀)) L_m²`
  have hLLm : L ≤ Lm := hLm
  have hηL : η * L ^ 2 ≤ (E + 7 / (6 * S0)) * Lm ^ 2 := by
    have : L ^ 2 ≤ Lm ^ 2 := pow_le_pow_left₀ hL0.le hLLm 2
    exact mul_le_mul (by linarith) this (by positivity) (by positivity)
  -- `exp η ≤ 1 + 1.02 η`
  have hexp : Real.exp η ≤ 1 + 1.02 * η := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < 1 - η := by linarith
    have h4 : Real.exp η * (1 - η) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos η).le; linarith
    by_contra! hc
    have : (1 + 1.02 * η) * (1 - η) < Real.exp η * (1 - η) := mul_lt_mul_of_pos_right hc h3
    nlinarith only [this, h4, hη0, hη1]
  set G := Real.exp Real.eulerMascheroniConstant with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hG1 := exp_gamma_lt
  have hF : ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) ≤ G * L + 1.02 * (G * η * L) := by
    have hpos : 0 < ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) := prod_pos hFpos
    rw [← Real.exp_log hpos]
    calc Real.exp (Real.log (∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)))) ≤
          Real.exp (Real.log L + Real.eulerMascheroniConstant + η) := Real.exp_le_exp.2 hlogle
      _ = L * G * Real.exp η := by rw [Real.exp_add, Real.exp_add, Real.exp_log hL0]
      _ ≤ L * G * (1 + 1.02 * η) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = G * L + 1.02 * (G * η * L) := by ring
  -- `θ(x)` bounds
  have hθ := abs_le.1 hθc
  set u := cθ / sx with hu
  have hu0 : 0 ≤ u := by positivity
  have hsxS : (S0 : ℝ) ≤ sx := hSs.trans hssx
  have hu1 : u ≤ 2.37 / 316 :=
    (div_le_div_of_nonneg_left hcθ (by positivity) hsxS).trans hcu
  have hθx : cθ * sx = x * u := by
    have hss2 : sx * sx = x := Real.mul_self_sqrt hx0.le
    rw [hu, mul_div_assoc', eq_div_iff hsx0.ne']
    linear_combination cθ * hss2
  rw [hθx] at hθ
  have hθ0 : 0 < thetaN x := by nlinarith only [hθ.1, hx0, hu1, hu0]
  have hlθ1 : L - 2 * u ≤ Real.log (thetaN x) := by
    have h1 : (x : ℝ) * (1 - u) ≤ thetaN x := by linarith
    have h2 : Real.log ((x : ℝ) * (1 - u)) ≤ Real.log (thetaN x) :=
      Real.log_le_log (by nlinarith only [hx0, hu1, hu0]) h1
    rw [Real.log_mul hx0.ne' (by linarith)] at h2
    have h3 := Real.one_sub_inv_le_log_of_pos (x := 1 - u) (by linarith)
    have h4 : 1 - (1 - u)⁻¹ ≥ -2 * u := by
      have hu' : (1 : ℝ) - u ≠ 0 := by linarith
      rw [ge_iff_le, show 1 - (1 - u)⁻¹ = -(u / (1 - u)) by field_simp; ring]
      have : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hu0, hu1]
      linarith
    linarith
  have hlθ2 : Real.log (thetaN x) ≤ L + u := by
    have h1 : thetaN x ≤ (x : ℝ) * (1 + u) := by linarith
    have h2 := Real.log_le_log hθ0 h1
    rw [Real.log_mul hx0.ne' (by linarith)] at h2
    have h3 := Real.log_le_sub_one_of_pos (x := 1 + u) (by linarith)
    linarith
  have hlθ0 : 0 < Real.log (thetaN x) := by linarith
  have hc : 2.5 / L ≤ 2.50637 / Real.log (thetaN x) := by
    rw [div_le_div_iff₀ hL0 hlθ0]; nlinarith only [hlθ2, hu1, hL11]
  have hGL : G * L - 2 * (G * u) ≤ G * Real.log (thetaN x) := by
    have := mul_le_mul_of_nonneg_left hlθ1 hG0.le
    have e : G * (L - 2 * u) = G * L - 2 * (G * u) := by ring
    linarith
  have huL : u * L ≤ cθ / S0 * Lm := by
    have h1 : u ≤ cθ / S0 := div_le_div_of_nonneg_left hcθ (by positivity) hsxS
    exact mul_le_mul h1 hLLm hL0.le (by positivity)
  have key : 1.02 * (G * η * L) + 2 * (G * u) < 2.5 / L := by
    rw [lt_div_iff₀ hL0]
    have hk : (1.02 * (G * η * L) + 2 * (G * u)) * L = G * (1.02 * (η * L ^ 2) + 2 * (u * L)) := by
      ring
    rw [hk]
    have hb : 1.02 * (η * L ^ 2) + 2 * (u * L) ≤
        1.02 * ((E + 7 / (6 * S0)) * Lm ^ 2) + 2 * (cθ / S0 * Lm) := by
      linarith
    have hb0 : 0 ≤ 1.02 * (η * L ^ 2) + 2 * (u * L) := by positivity
    calc G * (1.02 * (η * L ^ 2) + 2 * (u * L)) ≤
          1.95 * (1.02 * ((E + 7 / (6 * S0)) * Lm ^ 2) + 2 * (cθ / S0 * Lm)) :=
          mul_le_mul hG1.le hb hb0 (by norm_num)
      _ < 2.5 := hc2
  linarith only [hF, hGL, hc, key]

theorem log_le_of_exp {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2.7182818283 ^ k) : Real.log x ≤ k := by
  rw [Real.log_le_iff_le_exp hx]
  calc x ≤ 2.7182818283 ^ k := h
    _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
    _ = Real.exp k := by rw [← Real.exp_natCast_mul, mul_one]

theorem log_3e5_le : Real.log 300000 ≤ 12.62 := by
  refine TernaryGoldbach.Explicit.log_le_of_le_exp'' (by norm_num) ?_
  have h := TernaryGoldbach.Explicit.exp_split_ge' 12 (u := 0.62) (by norm_num) 8
  have e : ((12 : ℕ) : ℝ) + 0.62 = 12.62 := by norm_num
  rw [e] at h; refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_1e6_le : Real.log 1000000 ≤ 13.82 := by
  refine TernaryGoldbach.Explicit.log_le_of_le_exp'' (by norm_num) ?_
  have h := TernaryGoldbach.Explicit.exp_split_ge' 13 (u := 0.82) (by norm_num) 8
  have e : ((13 : ℕ) : ℝ) + 0.82 = 13.82 := by norm_num
  rw [e] at h; refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_5e6_le : Real.log 5000000 ≤ 15.43 := by
  refine TernaryGoldbach.Explicit.log_le_of_le_exp'' (by norm_num) ?_
  have h := TernaryGoldbach.Explicit.exp_split_ge' 15 (u := 0.43) (by norm_num) 8
  have e : ((15 : ℕ) : ℝ) + 0.43 = 15.43 := by norm_num
  rw [e] at h; refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_5e7_le : Real.log 50000000 ≤ 17.73 := by
  refine TernaryGoldbach.Explicit.log_le_of_le_exp'' (by norm_num) ?_
  have h := TernaryGoldbach.Explicit.exp_split_ge' 17 (u := 0.73) (by norm_num) 8
  have e : ((17 : ℕ) : ℝ) + 0.73 = 17.73 := by norm_num
  rw [e] at h; refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

end TernaryGoldbach.Prelim
