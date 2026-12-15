/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.LambdaMuBounds
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveMain

/-! # Explicit squared logarithm bounds from the sieve and analytic estimates -/

@[expose] public section

open Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim

/-- `θ(n) ≤ n + 3√n` and `n − 5√n ≤ θ(n)` for `10⁶ ≤ n < 5·10⁷` (the sieve table). -/
theorem thetaN_sieve {n : ℕ} (h1 : 1000000 ≤ n) (h2 : n < 50000000) :
    thetaN n ≤ n + 3 * √(n : ℝ) ∧ (n : ℝ) - 5 * √(n : ℝ) ≤ thetaN n := by
  have h := SieveTab.sieve_table (t := (n : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
  unfold SieveTab.RtT at h
  rw [Nat.floor_natCast] at h
  have e : SmallTab.thS n = thetaN n := rfl
  rw [e] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- **(2.19) for `2·10⁶ ≤ N < 5·10⁷`** (`thetaN_sieve`). -/
theorem logsq_sieve {N : ℕ} (h1 : 2000000 ≤ N) (h2 : N < 50000000) :
    ∑ p ∈ (Ioc (N / 2) N).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * N * Real.log N := by
  have hNr : (2000000 : ℝ) ≤ N := by exact_mod_cast h1
  refine logsq_abel (N := N) h1 (A := 3) (B := 5) (m := 0.994999)
    (lam := 0.01027) (nu := 1) (r0 := 1000) (l0 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num) (by norm_num) le_rfl
    (thetaN_sieve (by omega) h2).1
    (fun n hn hn' => (thetaN_sieve (n := n) (by omega) (by omega)).2)
    (log_le_lam_sqrt (N₀ := 2000000) (by norm_num) hNr (by
      have := sqrt_ge_of_sq (x := 2000000) (a := 1414) (by norm_num)
      have := log_2e6_le
      linarith))
    (Real.log_nonneg (by linarith)) (by norm_num)

/-- **[H, (2.19)]** for integers `N > 2·10¹²`: `logsq_abel` with `A = B = e√N`, where
`e = 1/log³(N/2) + ε_pl ≤ 5.2·10⁻⁵` bounds `|θ(n) − n|/n` on `[N/2, N]` (`theta_explicit`) and
`e log N ≤ 0.01125`. -/
theorem logsq_large (hPlatt : PlattGRH) {N : ℕ} (hN : 2 * 10 ^ 12 < N) :
    ∑ p ∈ (Ioc (N / 2) N).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * N * Real.log N := by
  set a := N / 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have har2 : (N : ℝ) ≤ 2 * a + 1 := by exact_mod_cast (by omega : N ≤ 2 * a + 1)
  have har1 : (2 : ℝ) * a ≤ N := by exact_mod_cast (by omega : 2 * a ≤ N)
  have ha1 : (1e12 : ℝ) ≤ a := by
    have : (1000000000000 : ℝ) ≤ a := by exact_mod_cast (by omega : 1000000000000 ≤ a)
    exact le_trans (by norm_num) this
  set La := Real.log a with hLa
  have hLa27 : (27 : ℝ) ≤ La := by
    have := nat_le_log (N := (a : ℝ)) (k := 27)
      (le_trans (by norm_num : (2.7182818286 : ℝ) ^ 27 ≤ 1e12) ha1)
    exact_mod_cast this
  have hLN : Real.log N ≤ La + 0.7 := by
    have h1 : Real.log N ≤ Real.log (2.0001 * a) := Real.log_le_log hN0 (by linarith)
    rw [Real.log_mul (by norm_num) ha0.ne'] at h1
    have : Real.log 2.0001 ≤ 0.7 := by
      have h := Real.log_le_sub_one_of_pos (x := 2.0001 / 2) (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hLN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  obtain ⟨pl, hpl⟩ : ∃ pl : ℝ, pl = if La < 20000 then 4.92e-7 else 0 := ⟨_, rfl⟩
  have hpl0 : 0 ≤ pl := by rw [hpl]; split_ifs <;> norm_num
  have hpl1 : pl ≤ 4.92e-7 := by rw [hpl]; split_ifs <;> norm_num
  have hplL : pl * Real.log N ≤ 9.8404e-3 := by
    rw [hpl]; split_ifs with hL
    · linarith
    · rw [zero_mul]; norm_num
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / La ^ 3 + pl := ⟨_, rfl⟩
  have hLa3 : (19683 : ℝ) ≤ La ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27) hLa27 3
    norm_num at this; linarith
  have hLa3p : 0 < La ^ 3 := by linarith
  have he1 : e ≤ 5.2e-5 := by
    have : 1 / La ^ 3 ≤ 1 / 19683 := one_div_le_one_div_of_le (by norm_num) hLa3
    have h2 : (1 : ℝ) / 19683 ≤ 5.1e-5 := by norm_num
    rw [he]; linarith
  have he0 : 0 ≤ e := by
    have : 0 < 1 / La ^ 3 := div_pos one_pos hLa3p
    rw [he]; linarith
  have heL : e * Real.log N ≤ 0.01125 := by
    have h1 : Real.log N / La ^ 3 ≤ 1.408e-3 := by
      rw [div_le_iff₀ hLa3p]
      have : 729 * La ≤ La ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hLa27) (by linarith : (0 : ℝ) ≤ La + 27))
          (by linarith : (0 : ℝ) ≤ La)]
      linarith
    have e1 : e * Real.log N = Real.log N / La ^ 3 + pl * Real.log N := by rw [he]; ring
    linarith
  -- `|θ(n) − n| ≤ e n` on `[N/2, N]`
  have hθn : ∀ n : ℕ, a ≤ n → n ≤ N → |thetaN n - n| ≤ e * n := by
    intro n h1 h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn := thetaN_large hPlatt (n := n) (by omega)
    have hLn : La ≤ Real.log n := Real.log_le_log ha0 (by exact_mod_cast h1)
    have h3 : (n : ℝ) / Real.log n ^ 3 ≤ n / La ^ 3 :=
      div_le_div_of_nonneg_left hn0.le hLa3p (pow_le_pow_left₀ (by linarith) hLn 3)
    have h4 : epl n * n ≤ pl * n := by
      rw [hpl]; split_ifs with hL
      · exact mul_le_mul_of_nonneg_right (epl_le n) hn0.le
      · rw [epl_eq_zero (by push Not at hL; linarith), zero_mul]
    have e1 : e * n = n / La ^ 3 + pl * n := by rw [he]; ring
    linarith [hn.le]
  have hs0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  have hr2 : (√(N : ℝ) * (2 / 3)) ^ 2 = N * (4 / 9) := by
    rw [mul_pow, sq (√(N : ℝ)), hss]; norm_num
  have hBr : e * √(N : ℝ) / (√(N : ℝ) * (2 / 3)) = e * (3 / 2) := by
    rw [div_eq_iff (mul_ne_zero hs0.ne' (by norm_num))]; ring
  have hm1 : 1 / (√(N : ℝ) * (2 / 3)) ^ 2 ≤ 2e-12 := by
    rw [hr2, div_le_iff₀ (by linarith)]; linarith
  have e2 : (e * √(N : ℝ) + 0.70711 * (e * √(N : ℝ))) * (Real.log N / √(N : ℝ)) =
      1.70711 * e * (Real.log N / √(N : ℝ) * √(N : ℝ)) := by ring
  refine logsq_abel (N := N) (by omega) (A := e * √(N : ℝ)) (B := e * √(N : ℝ)) (m := 0.99)
    (lam := Real.log N / √(N : ℝ)) (nu := 1) (r0 := √(N : ℝ) * (2 / 3)) (l0 := 0)
    (mul_nonneg he0 hs0.le) (mul_nonneg he0 hs0.le) (mul_pos hs0 (by norm_num))
    (by rw [hr2]; linarith) (by norm_num) (by rw [hBr]; linarith) le_rfl ?_ ?_
    (div_mul_cancel₀ _ hs0.ne').ge hLN0 ?_
  · have := (abs_le.1 (hθn N (by omega) le_rfl)).2
    rw [mul_assoc, hss]; linarith
  · intro n h1 h2
    have hn := abs_le.1 (hθn n h1 h2.le)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsn : √(n : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h2.le)
    have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0
    have h3 : e * (√(n : ℝ) * √(n : ℝ)) ≤ e * (√(N : ℝ) * √(n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsn (Real.sqrt_nonneg _)) he0
    rw [hnn] at h3
    linarith [hn.1]
  · rw [e2, div_mul_cancel₀ _ hs0.ne']
    linarith

/-- The integer form of (2.19) on `[N/2, N]` for `N ≥ 4.6·10⁷`. -/
theorem logsq_ge (hPlatt : PlattGRH) {N : ℕ} (h : 46000000 ≤ N) :
    ∑ p ∈ (Ioc (N / 2) N).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * N * Real.log N := by
  rcases le_or_gt N (10 ^ 8) with h8 | h8
  · exact (logsq_r1 hPlatt) h h8
  rcases le_or_gt N 32000000000 with h10 | h10
  · exact (logsq_r2 hPlatt) h8 h10
  rcases le_or_gt N (2 * 10 ^ 12) with h12 | h12
  · exact (logsq_r3 hPlatt) h10 h12
  · exact (logsq_large hPlatt) h12

/-- From an integer bound on `(N/2, N]` to the real form on `(y/2, y]`. -/
theorem logsq_real {y c : ℝ} (hy : 1 ≤ y) (hc : 0 ≤ c)
    (h : ∑ p ∈ (Ioc (⌊y⌋₊ / 2) ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ c * ⌊y⌋₊ * Real.log ⌊y⌋₊) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ c * y * Real.log y := by
  set N := ⌊y⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : (Ioc ⌊y / 2⌋₊ N).filter Nat.Prime ⊆ (Ioc (N / 2) N).filter Nat.Prime := by
    apply filter_subset_filter
    apply Ioc_subset_Ioc_left
    apply Nat.le_floor
    have : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hmono := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg (Real.log p))
  have hrhs : c * (N : ℝ) * Real.log N ≤ c * y * Real.log y := by
    have h1 : Real.log N ≤ Real.log y := Real.log_le_log hN0 hNy
    have h2 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have := mul_le_mul hNy h1 h2 (by linarith)
    nlinarith
  linarith

/-- **[H, (2.19)]**: `∑_{y/2 < p ≤ y} (log p)² ≤ ½ y log y` for `y ≥ 2·10⁶`
([H]: `y ≥ 117`, from [RS75, Cor. 2] and a computation; the minor arcs use it for `y ≥ V ≥ 2·10⁶`).
By Abel summation from the sieve table (`logsq_sieve`, `y < 5·10⁷`), `psi_two_sided`
(`logsq_r1`–`logsq_r3`) and `theta_explicit` (`logsq_large`). -/
theorem sum_log_sq_primes_le (hPlatt : PlattGRH) {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y := by
  refine logsq_real (by linarith) (by norm_num) ?_
  set N := ⌊y⌋₊
  have hN : 2000000 ≤ N := Nat.le_floor (by norm_num; linarith)
  rcases lt_or_ge N 50000000 with h | h
  · exact logsq_sieve hN h
  · exact (logsq_ge hPlatt) (by omega)

/-! ### Sums of `μ` -/

/- [H, (2.21)] (Ramaré [Ram13]: `|∑_{n ≤ x} μ(n)/n| ≤ 0.03/log x` for `x ≥ 11815`) is replaced by
`|∑_{n ≤ x} μ(n)/n| log x ≤ mprof(x)` (`mprof ≤ 0.14`) for `x ≥ 11815`, `moebius_profile` in
`Prelim/MoebiusProfile.lean`. The bound `|M(x)| ≤ x/4345` for `x ≥ 2 160 535`
is obtained by the Schoenfeld induction using `PlattGRH`. -/

/- [H, (2.22)] (Ramaré [Ramb]: constant `4/5`) is proved with constant `2.8` in
`Prelim/LiouvilleBound.lean` (`abs_sum_moebius_div_coprime_le_log`), by Ramaré's Liouville route
(Acta Arith. 165 (2014)) from the `q = 1` bound of `Prelim/MoebiusBound.lean`. -/

/- [H, (2.24)] (Helfgott's computation, `x ≤ 10¹²`) is proved for `0 < x < 11815` in
`Prelim/LiouvilleBound.lean` (`abs_sum_moebius_div_le_sqrt`, kernel-checked in
`Prelim/SmallMoebius.lean`). -/

end TernaryGoldbach.Prelim
