/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.LambdaMu
public import LeanPool.TernaryGoldbach.Prelim.MertensProductBounds

/-! # Mertens bounds on intermediate ranges and the totient-ratio estimate -/

@[expose] public section

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Prelim

open TernaryGoldbach.PNTMertens

/-- The envelope `c(n)` of `|ψ(n) − n|/√n` on `[12, 10¹⁵]`: `1` below `10⁶` (`small_table`), `5` up
  to
`5·10⁷` (`thetaN_sieve`, `nonprime_small`), then `31.5`, `35.5`, `72` (`cB`). -/
noncomputable def cE (n : ℕ) : ℝ :=
  1 + 4 * (if 999999 < n then 1 else 0) + 26.5 * (if 49999999 < n then 1 else 0) +
    4 * (if 10 ^ 8 < n then 1 else 0) + 36.5 * (if 32000000000 < n then 1 else 0)

theorem psi_cE (hPlatt : PlattGRH)
    {n : ℕ} (h12 : 12 ≤ n) (h17 : n ≤ 10 ^ 15) : |psiN n - n| ≤ cE n * √(n : ℝ) := by
  have hs := Real.sqrt_nonneg (n : ℝ)
  rcases lt_or_ge n 1000000 with h6 | h6
  · have hb := (psi_two_sided hPlatt) h12 (by omega)
    rw [cB_small h6] at hb
    have : cE n = 1 := by unfold cE; simp only [ite_eq_right (show ¬ 999999 < n by omega),
      ite_eq_right (show ¬ 49999999 < n by omega), ite_eq_right (show ¬ 10 ^ 8 < n by omega),
      ite_eq_right (show ¬ 32000000000 < n by omega)]; norm_num
    rw [this]; exact hb
  rcases lt_or_ge n 50000000 with h7 | h7
  · obtain ⟨hu, hl⟩ := thetaN_sieve h6 h7
    have hθψ := thetaN_le_psiN n
    have hnp := (nonprime_small hPlatt) n (by omega) (by omega)
    have he := psiN_eq n
    have : cE n = 5 := by unfold cE; simp only [ite_eq_left (show 999999 < n by omega),
      ite_eq_right (show ¬ 49999999 < n by omega), ite_eq_right (show ¬ 10 ^ 8 < n by omega),
      ite_eq_right (show ¬ 32000000000 < n by omega)]; norm_num
    rw [this, abs_le]; constructor <;> linarith
  have hb := (psi_two_sided hPlatt) h12 (by omega)
  rcases le_or_gt n (10 ^ 8) with h8 | h8
  · have hc := cB_le_315 (n := n) (by omega) h8
    have : cE n = 31.5 := by unfold cE; simp only [ite_eq_left (show 999999 < n by omega),
      ite_eq_left (show 49999999 < n by omega), ite_eq_right (show ¬ 10 ^ 8 < n by omega),
      ite_eq_right (show ¬ 32000000000 < n by omega)]; norm_num
    rw [this]; exact hb.trans (mul_le_mul_of_nonneg_right hc hs)
  rcases le_or_gt n 32000000000 with h10 | h10
  · have hc := cB_le_355 (n := n) h10
    have : cE n = 35.5 := by unfold cE; simp only [ite_eq_left (show 999999 < n by omega),
      ite_eq_left (show 49999999 < n by omega), ite_eq_left (show 10 ^ 8 < n by omega),
      ite_eq_right (show ¬ 32000000000 < n by omega)]; norm_num
    rw [this]; exact hb.trans (mul_le_mul_of_nonneg_right hc hs)
  · have hc := cB_le_72 h17
    have : cE n = 72 := by unfold cE; simp only [ite_eq_left (show 999999 < n by omega),
      ite_eq_left (show 49999999 < n by omega), ite_eq_left (show 10 ^ 8 < n by omega),
      ite_eq_left (show 32000000000 < n by omega)]; norm_num
    rw [this]; exact hb.trans (mul_le_mul_of_nonneg_right hc hs)

/-- `cE` written with the coefficients of a bin: `c₀` absorbs the thresholds below `M`. -/
theorem cE_eq {n : ℕ} {c₀ d₁ d₂ d₃ d₄ : ℝ}
    (h : cE n = c₀ + d₁ * (if 999999 < n then 1 else 0) + d₂ * (if 49999999 < n then 1 else 0) +
      d₃ * (if 10 ^ 8 < n then 1 else 0) + d₄ * (if 32000000000 < n then 1 else 0)) :
    |psiN n - n| ≤ cE n * √(n : ℝ) → |psiN n - n| ≤ (c₀ + d₁ * (if 999999 < n then 1 else 0) +
      d₂ * (if 49999999 < n then 1 else 0) + d₃ * (if 10 ^ 8 < n then 1 else 0) +
      d₄ * (if 32000000000 < n then 1 else 0)) * √(n : ℝ) := by
  rw [h]; exact id

theorem lnat (N : ℝ) (k : ℕ) (h : (2.7182818286 : ℝ) ^ k ≤ N) : (k : ℝ) ≤ Real.log N := nat_le_log h

/-- **[RS62, Thm 15] for `10⁵ ≤ x < 10¹²`**: seven bins, each with `E2_le_bin` and `F_mid_gen`. -/
theorem F_mid (hPlatt : PlattGRH) {x : ℕ} (hx1 : 100000 ≤ x) (hx2 : x < 10 ^ 12) :
    ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) <
      Real.exp Real.eulerMascheroniConstant * Real.log (thetaN x) +
        2.50637 / Real.log (thetaN x) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxr : (100000 : ℝ) ≤ x := by exact_mod_cast hx1
  have hlogmono : ∀ y : ℝ, (x : ℝ) ≤ y → Real.log x ≤ Real.log y :=
    fun y hy => Real.log_le_log hx0 hy
  have hcM : ∀ c₀ : ℝ, cE x = c₀ → |psiN x - x| ≤ c₀ * √(x : ℝ) := fun c₀ h => by
    rw [← h]; exact (psi_cE hPlatt) (by omega) (by omega)
  have hθlo : x < 1000000 → |thetaN x - x| ≤ 2.3662 * √(x : ℝ) := fun h => by
    obtain ⟨h1, h2⟩ := theta_small_two_sided (n := x) (by omega) h
    rw [abs_le]; constructor <;> (unfold thetaN; linarith)
  have hθsv : 1000000 ≤ x → x < 50000000 → |thetaN x - x| ≤ 5 * √(x : ℝ) := fun h1 h2 => by
    obtain ⟨a, b⟩ := thetaN_sieve h1 h2
    have := Real.sqrt_nonneg (x : ℝ)
    rw [abs_le]; constructor <;> linarith
  have hθcB : ∀ c : ℝ, cB x ≤ c → |thetaN x - x| ≤ (c + 1.4262) * √(x : ℝ) := fun c hc =>
    ((thetaN_close_cB hPlatt) (by omega) hx2).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg _))
  rcases lt_or_ge x 300000 with h1 | h1
  · -- `[10⁵, 3·10⁵)`
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 1) (d₁ := 4) (d₂ := 26.5)
        (d₃ := 4) (d₄ := 36.5)
      (L₀ := 11) (s₀ := 316) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun n hn h17 => cE_eq (by unfold cE; ring) ((psi_cE hPlatt) (by omega) h17))
      (hcM 1 (by unfold cE; simp only [ite_eq_right (show ¬ 999999 < x by omega),
        ite_eq_right (show ¬ 49999999 < x by omega), ite_eq_right (show ¬ 10 ^ 8 < x by omega),
        ite_eq_right (show ¬ 32000000000 < x by omega)]; norm_num))
      (by exact_mod_cast lnat x 11 (by norm_num; linarith only [hxr])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith)) (by norm_num)
    refine F_mid_gen (S0 := 316) (Lm := 12.62) (cθ := 2.3662) hx1 le_rfl (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 300000 (by exact_mod_cast h1.le)).trans log_3e5_le) hE (hθlo (by omega))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases lt_or_ge x 1000000 with h2 | h2
  · -- `[3·10⁵, 10⁶)`
    have hlower : (300000 : ℝ) ≤ x := by exact_mod_cast h1
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 1) (d₁ := 4) (d₂ := 26.5)
        (d₃ := 4) (d₄ := 36.5)
      (L₀ := 12) (s₀ := 547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun n hn h17 => cE_eq (by unfold cE; ring) ((psi_cE hPlatt) (by omega) h17))
      (hcM 1 (by unfold cE; simp only [ite_eq_right (show ¬ 999999 < x by omega),
        ite_eq_right (show ¬ 49999999 < x by omega), ite_eq_right (show ¬ 10 ^ 8 < x by omega),
        ite_eq_right (show ¬ 32000000000 < x by omega)]; norm_num))
      (by exact_mod_cast lnat x 12 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 547) (Lm := 13.82) (cθ := 2.3662) hx1 (by norm_num) (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 1000000 (by exact_mod_cast h2.le)).trans log_1e6_le) hE (hθlo h2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hc5 : ∀ n : ℕ, x < n → n ≤ 10 ^ 15 → |psiN n - n| ≤ (5 + 0 * (if 999999 < n then 1 else 0) +
      26.5 * (if 49999999 < n then 1 else 0) + 4 * (if 10 ^ 8 < n then 1 else 0) +
      36.5 * (if 32000000000 < n then 1 else 0)) * √(n : ℝ) := fun n hn h17 =>
    cE_eq (by unfold cE; rw [ite_eq_left (show 999999 < n by omega)]; ring) ((psi_cE hPlatt)
        (by omega) h17)
  have hcM5 : x < 50000000 → |psiN x - x| ≤ 5 * √(x : ℝ) := fun h => hcM 5 (by
    unfold cE; simp only [ite_eq_left (show 999999 < x by omega),
      ite_eq_right (show ¬ 49999999 < x by omega), ite_eq_right (show ¬ 10 ^ 8 < x by omega),
      ite_eq_right (show ¬ 32000000000 < x by omega)]; norm_num)
  rcases lt_or_ge x 5000000 with h3 | h3
  · -- `[10⁶, 5·10⁶)`
    have hlower : (1000000 : ℝ) ≤ x := by exact_mod_cast h2
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 5) (d₁ := 0) (d₂ := 26.5)
        (d₃ := 4) (d₄ := 36.5)
      (L₀ := 13) (s₀ := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc5 (hcM5 (by omega))
      (by exact_mod_cast lnat x 13 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 1000) (Lm := 15.43) (cθ := 5) hx1 (by norm_num) (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 5000000 (by exact_mod_cast h3.le)).trans log_5e6_le) hE (hθsv h2 (by omega)) (by
        norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  rcases lt_or_ge x 50000000 with h4 | h4
  · -- `[5·10⁶, 5·10⁷)`
    have hlower : (5000000 : ℝ) ≤ x := by exact_mod_cast h3
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 5) (d₁ := 0) (d₂ := 26.5)
        (d₃ := 4) (d₄ := 36.5)
      (L₀ := 15) (s₀ := 2236) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc5 (hcM5 h4)
      (by exact_mod_cast lnat x 15 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 2236) (Lm := 17.73) (cθ := 5) hx1 (by norm_num) (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 50000000 (by exact_mod_cast h4.le)).trans log_5e7_le) hE (hθsv (by omega) h4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt x (10 ^ 8) with h5 | h5
  · -- `[5·10⁷, 10⁸]`
    have hlower : (50000000 : ℝ) ≤ x := by exact_mod_cast h4
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 31.5) (d₁ := 0) (d₂ := 0)
        (d₃ := 4) (d₄ := 36.5)
      (L₀ := 17) (s₀ := 7071) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun n hn h17 => cE_eq (by unfold cE; rw [ite_eq_left (show 999999 < n by omega),
        ite_eq_left (show 49999999 < n by omega)]; ring) ((psi_cE hPlatt) (by omega) h17))
      (hcM 31.5 (by unfold cE; simp only [ite_eq_left (show 999999 < x by omega),
        ite_eq_left (show 49999999 < x by omega), ite_eq_right (show ¬ 10 ^ 8 < x by omega),
        ite_eq_right (show ¬ 32000000000 < x by omega)]; norm_num))
      (by exact_mod_cast lnat x 17 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 7071) (Lm := 18.421) (cθ := 31.5 + 1.4262) hx1 (by norm_num)
      (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 100000000 (by exact_mod_cast h5)).trans log_1e8_le) hE
      (hθcB 31.5 (cB_le_315 (by omega) h5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt x 32000000000 with h6 | h6
  · -- `(10⁸, 3.2·10¹⁰]`
    have hlower : (100000000 : ℝ) < x := by
      exact_mod_cast (show 100000000 < x by omega)
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 35.5) (d₁ := 0) (d₂ := 0)
        (d₃ := 0) (d₄ := 36.5)
      (L₀ := 18) (s₀ := 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun n hn h17 => cE_eq (by unfold cE; rw [ite_eq_left (show 999999 < n by omega),
        ite_eq_left (show 49999999 < n by omega), ite_eq_left (show 10 ^ 8 < n by omega)]; ring)
        ((psi_cE hPlatt) (by omega) h17))
      (hcM 35.5 (by unfold cE; simp only [ite_eq_left (show 999999 < x by omega),
        ite_eq_left (show 49999999 < x by omega), ite_eq_left (show 10 ^ 8 < x by omega),
        ite_eq_right (show ¬ 32000000000 < x by omega)]; norm_num))
      (by exact_mod_cast lnat x 18 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 10000) (Lm := 24.19) (cθ := 35.5 + 1.4262) hx1 (by norm_num)
      (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 32000000000 (by exact_mod_cast h6)).trans log_32e9_le) hE
      (hθcB 35.5 (cB_le_355 h6)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- `(3.2·10¹⁰, 10¹²)`
    have hlower : (32000000000 : ℝ) < x := by exact_mod_cast h6
    have hE := E2_le_bin hPlatt (M := x) hx1 (by omega) (c₀ := 72) (d₁ := 0) (d₂ := 0)
        (d₃ := 0) (d₄ := 0)
      (L₀ := 24) (s₀ := 178885) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num)
      (fun n hn h17 => cE_eq (by unfold cE; rw [ite_eq_left (show 999999 < n by omega),
        ite_eq_left (show 49999999 < n by omega), ite_eq_left (show 10 ^ 8 < n by omega),
        ite_eq_left (show 32000000000 < n by omega)]; ring) ((psi_cE hPlatt) (by omega) h17))
      (hcM 72 (by unfold cE; simp only [ite_eq_left (show 999999 < x by omega),
        ite_eq_left (show 49999999 < x by omega), ite_eq_left (show 10 ^ 8 < x by omega),
        ite_eq_left (show 32000000000 < x by omega)]; norm_num))
      (by exact_mod_cast lnat x 24 (by norm_num; linarith only [hlower])) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hlower])) (by norm_num)
    refine F_mid_gen (S0 := 178885) (Lm := 27.632) (cθ := 72 + 1.4262) hx1 (by norm_num)
      (by
        rw [Nat.le_sqrt]
        omega)
      ((hlogmono 1e12 (by
        rw [show (1e12 : ℝ) = 1000000000000 by norm_num]
        exact_mod_cast (show x ≤ 1000000000000 by omega))).trans log_1e12_le) hE
      (hθcB 72 (cB_le_72 (by omega))) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `q/φ(q) = ∏_{p ∣ q} p/(p−1)`. -/
theorem div_totient_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / Nat.totient q = ∏ p ∈ q.primeFactors, ((p : ℝ) / (p - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors q
  have h' : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      q * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]; congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hP : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hP.ne']
  linarith

/-- The `p/(p−1)` factors decrease. -/
theorem frac_anti {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    (a : ℝ) / (a - 1) ≤ (b : ℝ) / (b - 1) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Exchange: a set of `k` primes has `∏ p/(p−1)` at most, and product at least, those of the first
`k` primes. -/
theorem exch (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, ((p : ℝ) / (p - 1)) ≤
        ∏ i ∈ range P.card, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) ∧
      ∏ i ∈ range P.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ P, p := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a.Prime := hP a (mem_insert_self a s)
    have ih := ih (fun p hp => hP p (mem_insert_of_mem hp))
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    -- `a ≥ nth (card s)`
    have hcount : s.card < Nat.count Nat.Prime (a + 1) := by
      rw [Nat.count_eq_card_filter_range]
      have : insert a s ⊆ (range (a + 1)).filter (fun x => Nat.Prime x) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨mem_range.2 (by omega), ha⟩
        · exact mem_filter.2 ⟨mem_range.2 (by have := hlt x hx; omega),
            hP x (mem_insert_of_mem hx)⟩
      have := card_le_card this
      rw [card_insert_of_notMem has] at this
      omega
    have hnth : Nat.nth Nat.Prime s.card ≤ a := by
      have := Nat.nth_lt_of_lt_count hcount; omega
    have hn2 : 2 ≤ Nat.nth Nat.Prime s.card := (Nat.prime_nth_prime _).two_le
    rw [card_insert_of_notMem has, prod_insert has, prod_insert has, prod_range_succ,
      prod_range_succ]
    constructor
    · have h1 := frac_anti hn2 hnth
      have h0 : (0 : ℝ) ≤ (a : ℝ) / (a - 1) := by
        have : (1 : ℝ) < a := by exact_mod_cast ha.one_lt
        exact div_nonneg (by linarith) (by linarith)
      have h0' : (0 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) / (p - 1)) := by
        refine prod_nonneg fun p hp => ?_
        have : (1 : ℝ) < p := by exact_mod_cast (hP p (mem_insert_of_mem hp)).one_lt
        exact div_nonneg (by linarith) (by linarith)
      calc (a : ℝ) / (a - 1) * ∏ p ∈ s, ((p : ℝ) / (p - 1)) ≤
            (Nat.nth Nat.Prime s.card : ℝ) / (Nat.nth Nat.Prime s.card - 1) *
              ∏ i ∈ range s.card, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) :=
            mul_le_mul h1 ih.1 h0' (by
              have : (2 : ℝ) ≤ Nat.nth Nat.Prime s.card := by exact_mod_cast hn2
              exact div_nonneg (by linarith) (by linarith))
        _ = _ := by ring
    · calc (∏ i ∈ range s.card, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime s.card ≤
            (∏ p ∈ s, p) * a := Nat.mul_le_mul ih.2 hnth
        _ = a * ∏ p ∈ s, p := by ring

/-- The first `k` primes are the primes up to the `k`-th one. -/
theorem image_nth (k : ℕ) (hk : 1 ≤ k) :
    (range k).image (Nat.nth Nat.Prime) = (Icc 1 (Nat.nth Nat.Prime (k - 1))).filter Nat.Prime := by
  ext p
  simp only [mem_image, mem_range, mem_filter, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨(Nat.prime_nth_prime i).one_lt.le,
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)⟩, Nat.prime_nth_prime i⟩
  · rintro ⟨⟨_, hp⟩, hpp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hpp⟩
    have h1 := Nat.count_monotone Nat.Prime hp
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h1
    have h2 : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 1) := by
      rw [Nat.count_succ]; simp [hpp]
    omega

theorem F_all (hPlatt : PlattGRH) {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) :
    ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) <
      Real.exp Real.eulerMascheroniConstant * Real.log (thetaN x) +
        2.50637 / Real.log (thetaN x) := by
  rcases le_or_gt x (10 ^ 5) with h | h
  · exact MertProd.mertens_product_kernel x hx h5 h
  rcases lt_or_ge x (10 ^ 12) with h' | h'
  · exact (F_mid hPlatt) (by omega) h'
  · exact (F_large hPlatt) h'

theorem exp_gamma_ge : 1.625 ≤ Real.exp Real.eulerMascheroniConstant := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  have h2 : Real.exp (1 / 2) ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.exp_le_exp.2 Real.one_half_lt_eulerMascheroniConstant.le
  norm_num at h1; linarith

theorem bigF_gt {r : ℝ} (hr : 3 ≤ r) :
    3.75 < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r) := by
  have hl1 : 1 < Real.log r := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact Real.exp_one_lt_d9.trans_le (by linarith)
  set t := Real.log (Real.log r)
  have ht : 0 < t := Real.log_pos hl1
  have hG := exp_gamma_ge
  have h1 : 1.625 * t ≤ Real.exp Real.eulerMascheroniConstant * t :=
    mul_le_mul_of_nonneg_right hG ht.le
  have h2 : 3.75 < 1.625 * t + 2.50637 / t := by
    rw [← sub_pos]
    have e : 1.625 * t + 2.50637 / t - 3.75 = (1.625 * t ^ 2 - 3.75 * t + 2.50637) / t := by
      field_simp; ring
    rw [e]; apply div_pos _ ht
    nlinarith [sq_nonneg (t - 1.15385)]
  linarith

/-- **[H, Lemma C.2.2]** ([RS62, Thm. 15]): `q/φ(q) < e^γ log log r + 2.50637/log log r` for `q ≥
  1`,
`r ≥ max(3, q)`. -/
theorem div_totient_lt (hPlatt : PlattGRH)
    {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 3 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r) := by
  set P := q.primeFactors with hP
  set k := P.card with hk
  set G := Real.exp Real.eulerMascheroniConstant with hGdef
  have hex := exch P (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [div_totient_eq_prod hq]
  have hF3 := bigF_gt hr
  have hgpos : ∀ i, (0 : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1) := by
    intro i
    have : (2 : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (Nat.prime_nth_prime i).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hg1 : ∀ i, (1 : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1) := by
    intro i
    have : (2 : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (Nat.prime_nth_prime i).two_le
    rw [le_div_iff₀ (by linarith)]; linarith
  rcases le_or_gt k 3 with hk3 | hk3
  · have h1 : ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) ≤
        ∏ i ∈ range 3, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) :=
      prod_le_prod_of_subset_of_one_le₀ (range_subset_range.2 hk3) (fun i _ => hgpos i)
        (fun i _ _ => hg1 i)
    have h2 : ∏ i ∈ range 3, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) = 3.75 := by
      simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
      norm_num
    linarith [hex.1]
  -- `k ≥ 4`: compare with the primes up to `x = p_k`
  set x := Nat.nth Nat.Prime (k - 1) with hx
  have himg := image_nth k (by omega)
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (range k : Set ℕ) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  have hprodF : ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) =
      ∏ p ∈ (Icc 1 x).filter Nat.Prime, ((p : ℝ) / (p - 1)) := by
    rw [← himg, prod_image (fun a ha b hb h => hinj ha hb h)]
  have hθ : thetaN x = Real.log (∏ i ∈ range k, (Nat.nth Nat.Prime i : ℝ)) := by
    rw [thetaN, ← himg, sum_image (fun a ha b hb h => hinj ha hb h), Real.log_prod]
    intro i _
    exact_mod_cast (Nat.prime_nth_prime i).pos.ne'
  have hx7 : 7 ≤ x := by
    rw [hx, ← Nat.nth_prime_three_eq_seven]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hF := (F_all hPlatt) (Nat.prime_nth_prime (k - 1)) (le_trans (by norm_num : 5 ≤ 7) hx7)
  rw [← hx] at hF
  -- `θ(x) ≤ log r`
  have hprodpos : (0 : ℝ) < ∏ i ∈ range k, (Nat.nth Nat.Prime i : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast (Nat.prime_nth_prime i).pos
  have hθr : thetaN x ≤ Real.log r := by
    rw [hθ]
    apply Real.log_le_log hprodpos
    have h1 : ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ q :=
      hex.2.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
    have h2 : ((∏ i ∈ range k, Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ q := by exact_mod_cast h1
    push_cast at h2
    linarith
  -- `θ(x) ≥ log 210 ≥ 4`
  have hθ4 : 4 ≤ thetaN x := by
    rw [hθ]
    have h1 : ∏ i ∈ range 4, Nat.nth Nat.Prime i ≤ ∏ i ∈ range k, Nat.nth Nat.Prime i :=
      prod_le_prod_of_subset_of_one_le (range_subset_range.2 (by omega))
        (fun i _ _ => (Nat.prime_nth_prime i).one_lt.le)
    have h2 : ∏ i ∈ range 4, Nat.nth Nat.Prime i = 210 := by
      simp only [prod_range_succ, prod_range_zero, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
      norm_num
    rw [h2] at h1
    have h3 : (210 : ℝ) ≤ ∏ i ∈ range k, (Nat.nth Nat.Prime i : ℝ) := by exact_mod_cast h1
    rw [Real.le_log_iff_exp_le hprodpos]
    have := Real.exp_one_lt_d9
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 4
      _ ≤ 210 := by norm_num
      _ ≤ _ := h3
  -- monotonicity of `t ↦ G t + c/t`
  set t₁ := Real.log (thetaN x) with ht₁
  set t₂ := Real.log (Real.log r) with ht₂
  have ht₁0 : 1.386 ≤ t₁ := by
    have : Real.log 4 ≤ t₁ := Real.log_le_log (by norm_num) hθ4
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have ht₁₂ : t₁ ≤ t₂ := Real.log_le_log (by linarith) hθr
  have hG := exp_gamma_ge
  have hmono : G * t₁ + 2.50637 / t₁ ≤ G * t₂ + 2.50637 / t₂ := by
    have ht0 : 0 < t₁ := by linarith
    have ht0' : 0 < t₂ := by linarith
    have e : G * t₂ + 2.50637 / t₂ - (G * t₁ + 2.50637 / t₁) =
        (t₂ - t₁) * (G - 2.50637 / (t₁ * t₂)) := by field_simp; ring
    have h1 : 2.50637 / (t₁ * t₂) ≤ 1.625 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : 0 ≤ (t₂ - t₁) * (G - 2.50637 / (t₁ * t₂)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith [hex.1]

end TernaryGoldbach.Prelim
