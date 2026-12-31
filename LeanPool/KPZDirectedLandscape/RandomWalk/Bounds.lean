/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
import LeanPool.KPZDirectedLandscape.RandomWalk.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
# Simple random walk: central and tail bounds

The Wallis bounds for the central binomial coefficient, the uniform bound `p_m(z) ≤ m^{-1/2}`,
the lower bound `(π m)^{-1/2} ≤ p_m(0)` for even `m ≥ 2`, and the Chernoff tail bound
`P(|S_m| ≥ r) ≤ 2 exp(-r²/(2m))`. These are the inputs of the Gaussian bounds and of the local
limit theorem.

Origin: Run 087 (leaves of pos_L1, proposed and calibrated by the intake audit).
-/

open Finset

public section

namespace RandomWalk

/-- Wallis bounds for the central binomial coefficient:
`1 / (π (n + 1/2)) ≤ (C(2n, n) / 4^n)²`, and `(C(2n, n) / 4^n)² ≤ 1 / (π n)` for `n ≥ 1`. -/
theorem centralBinom_div_four_pow_sq_bounds (n : ℕ) :
    1 / (Real.pi * ((n : ℝ) + 1 / 2)) ≤ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ∧
      (0 < n → ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / (Real.pi * n)) := by
  have hfac : (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]
    exact_mod_cast h
  have hW := Real.Wallis.W_eq_factorial_ratio n
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2fpos : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hkey : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 * ((2 * n + 1) * Real.Wallis.W n) = 1 := by
    rw [hW]
    have hcb : (n.centralBinom : ℝ) = ((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 := by
      rw [← hfac]; field_simp
    rw [hcb]
    have h4 : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h4]
    field_simp
    ring
  have hWpos := Real.Wallis.W_pos n
  have hWle := Real.Wallis.W_le n
  have hleW := Real.Wallis.le_W n
  set c := ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 with hc
  have hpi := Real.pi_pos
  have hn1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have hceq : c = 1 / ((2 * n + 1) * Real.Wallis.W n) := by
    rw [eq_div_iff (by positivity)]; exact hkey
  constructor
  · rw [hceq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hceq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2) * (2 * n + 2) =
        (2 * n + 1) * (Real.pi / 2) := by
      field_simp
    have h2 : (2 * n + 1) * (Real.pi / 2) ≤ Real.Wallis.W n * (2 * n + 2) := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hleW (by positivity)
    nlinarith


/-- `C(2n, n) / 4^n ≤ (π n)^{-1/2}` for `n ≥ 1`. -/
private lemma centralBinom_div_le {n : ℕ} (hn : 0 < n) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ (Real.sqrt (Real.pi * n))⁻¹ := by
  have h := (centralBinom_div_four_pow_sq_bounds n).2 hn
  rw [← Real.sqrt_inv]
  calc (n.centralBinom : ℝ) / 4 ^ n = |(n.centralBinom : ℝ) / 4 ^ n| :=
        (abs_of_nonneg (by positivity)).symm
    _ ≤ Real.sqrt (Real.pi * n)⁻¹ := Real.abs_le_sqrt (by rw [← one_div]; exact h)

/-- `p_m(z) ≤ m^{-1/2}` for every `m ≥ 1` and every `z`. -/
theorem walkProbability_le_inv_sqrt {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    walkProbability m z ≤ (Real.sqrt m)⁻¹ := by
  have hpi3 := Real.pi_gt_three
  rw [walkProbability_eq_choose]
  split_ifs with hg
  swap
  · positivity
  generalize (((m : ℤ) + z) / 2).toNat = a
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- even length `2n`, `n ≥ 1`
    have hn : 0 < n := by omega
    have hc : ((2 * n).choose a : ℝ) ≤ n.centralBinom := by
      exact_mod_cast Nat.choose_le_centralBinom _ _
    have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    rw [h4]
    calc ((2 * n).choose a : ℝ) / 4 ^ n
        ≤ (n.centralBinom : ℝ) / 4 ^ n := by gcongr
      _ ≤ (Real.sqrt (Real.pi * n))⁻¹ := centralBinom_div_le hn
      _ ≤ (Real.sqrt ((2 * n : ℕ) : ℝ))⁻¹ := by
          gcongr
          push_cast
          nlinarith [(Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  · -- odd length `2n + 1`
    have hc : ((2 * n + 1).choose a : ℝ) ≤ 2 * n.centralBinom := by
      have : (2 * n + 1).choose a ≤ 2 * n.centralBinom := by
        cases a with
        | zero => simp; have := Nat.centralBinom_pos n; omega
        | succ a =>
          rw [Nat.choose_succ_succ]
          have h1 := Nat.choose_le_centralBinom a n
          have h2 := Nat.choose_le_centralBinom a.succ n
          omega
      exact_mod_cast this
    have h4 : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      simp only [Nat.centralBinom_zero, Nat.cast_one, mul_one, pow_zero] at hc ⊢
      calc ((Nat.choose (2 * 0 + 1) a : ℕ) : ℝ) / 2
          ≤ 2 / 2 := by gcongr
        _ = (Real.sqrt ((2 * 0 + 1 : ℕ) : ℝ))⁻¹ := by norm_num
    · calc ((2 * n + 1).choose a : ℝ) / (2 * 4 ^ n)
          ≤ 2 * (n.centralBinom : ℝ) / (2 * 4 ^ n) := by gcongr
        _ = (n.centralBinom : ℝ) / 4 ^ n := by field_simp
        _ ≤ (Real.sqrt (Real.pi * n))⁻¹ := centralBinom_div_le hn
        _ ≤ (Real.sqrt ((2 * n + 1 : ℕ) : ℝ))⁻¹ := by
            gcongr
            push_cast
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith

/-- The even return probability is at least `(π m)^{-1/2}` for every even `m ≥ 2`. -/
theorem inv_sqrt_pi_mul_le_walkProbability_zero {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    (Real.sqrt (Real.pi * m))⁻¹ ≤ walkProbability m 0 := by
  obtain ⟨n, rfl⟩ := he
  have hn : 0 < n := by omega
  have hval : walkProbability (n + n) 0 = (n.centralBinom : ℝ) / 4 ^ n := by
    rw [walkProbability_eq_choose]
    split_ifs with hg
    · have h1 : ((((n + n : ℕ) : ℤ) + 0) / 2).toNat = n := by omega
      rw [h1, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
      norm_num
    · exact absurd ⟨by simp, by simp⟩ hg
  rw [hval]
  have h := (centralBinom_div_four_pow_sq_bounds n).1
  have hpos : (0 : ℝ) < Real.pi * ((n : ℝ) + 1 / 2) := by positivity
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (Real.sqrt (Real.pi * ((n + n : ℕ) : ℝ)))⁻¹
      ≤ (Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)))⁻¹ := by
        gcongr
        push_cast
        nlinarith [Real.pi_pos]
    _ = Real.sqrt (1 / (Real.pi * ((n : ℝ) + 1 / 2))) := by
        rw [← Real.sqrt_inv, one_div (Real.pi * ((n : ℝ) + 1 / 2))]
    _ ≤ Real.sqrt (((n.centralBinom : ℝ) / 4 ^ n) ^ 2) := Real.sqrt_le_sqrt h
    _ = (n.centralBinom : ℝ) / 4 ^ n := Real.sqrt_sq (by positivity)

/-- The moment generating identity `∑_e exp(θ S_e(m)) = (e^θ + e^{-θ})^m`. -/
private lemma sum_exp_walkPosition (m : ℕ) (θ : ℝ) :
    ∑ e : Fin m → Bool, Real.exp (θ * walkPosition e m) =
      (Real.exp θ + Real.exp (-θ)) ^ m := by
  have hpos : ∀ e : Fin m → Bool,
      walkPosition e m = ∑ j, (if e j then (1 : ℤ) else -1) := by
    intro e
    unfold walkPosition
    congr 1
    ext j
    simp
  have hb : (Real.exp θ + Real.exp (-θ)) =
      ∑ b : Bool, Real.exp (θ * ((if b then (1 : ℤ) else -1 : ℤ) : ℝ)) := by
    simp
  rw [hb, Fintype.sum_pow]
  refine Fintype.sum_congr _ _ fun e => ?_
  rw [hpos, Int.cast_sum, Finset.mul_sum, Real.exp_sum]

/-- The Chernoff tail bound: the proportion of words of length `m ≥ 1` with `|S_e(m)| ≥ r` is
at most `2 exp(-r² / (2m))`, for every `r ≥ 0`. -/
theorem card_le_abs_walkPosition_div_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter (fun e : Fin m → Bool => r ≤ |(walkPosition e m : ℝ)|)).card : ℝ) /
        (2 : ℝ) ^ m ≤ 2 * Real.exp (-(r ^ 2) / (2 * m)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hside : ∀ σ : ℝ, σ ^ 2 = 1 →
      ((univ.filter (fun e : Fin m → Bool => r ≤ σ * (walkPosition e m : ℝ))).card : ℝ) /
        (2 : ℝ) ^ m ≤ Real.exp (-(r ^ 2) / (2 * m)) := by
    intro σ hσ
    set θ := σ * r / m with hθ
    have hcard : ((univ.filter (fun e : Fin m → Bool => r ≤ σ * (walkPosition e m : ℝ))).card : ℝ)
        * Real.exp (r ^ 2 / m) ≤ (Real.exp θ + Real.exp (-θ)) ^ m := by
      rw [← sum_exp_walkPosition, ← nsmul_eq_mul, ← sum_const]
      calc ∑ _e ∈ univ.filter (fun e : Fin m → Bool => r ≤ σ * (walkPosition e m : ℝ)),
            Real.exp (r ^ 2 / m)
          ≤ ∑ e ∈ univ.filter (fun e : Fin m → Bool => r ≤ σ * (walkPosition e m : ℝ)),
              Real.exp (θ * walkPosition e m) := by
            refine sum_le_sum fun e he => Real.exp_le_exp.mpr ?_
            have he' : r ≤ σ * (walkPosition e m : ℝ) := (mem_filter.mp he).2
            rw [hθ, div_mul_eq_mul_div, le_div_iff₀ hmr, div_mul_cancel₀ _ hmr.ne']
            nlinarith [mul_le_mul_of_nonneg_left he' hr]
        _ ≤ ∑ e, Real.exp (θ * walkPosition e m) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have hcosh : (Real.exp θ + Real.exp (-θ)) ^ m ≤ 2 ^ m * Real.exp (r ^ 2 / (2 * m)) := by
      have h1 : Real.exp θ + Real.exp (-θ) ≤ 2 * Real.exp (θ ^ 2 / 2) := by
        have := Real.cosh_le_exp_half_sq θ
        rw [Real.cosh_eq] at this
        linarith
      have h2 : (m : ℝ) * (θ ^ 2 / 2) = r ^ 2 / (2 * m) := by
        rw [hθ, div_pow, mul_pow, hσ, one_mul]
        field_simp
      calc (Real.exp θ + Real.exp (-θ)) ^ m ≤ (2 * Real.exp (θ ^ 2 / 2)) ^ m :=
            pow_le_pow_left₀ (by positivity) h1 m
        _ = 2 ^ m * Real.exp (r ^ 2 / (2 * m)) := by
            rw [mul_pow, ← Real.exp_natCast_mul, h2]
    have hall := hcard.trans hcosh
    rw [div_le_iff₀ h2m]
    have hexp : Real.exp (-(r ^ 2) / (2 * m)) * 2 ^ m * Real.exp (r ^ 2 / m) =
        2 ^ m * Real.exp (r ^ 2 / (2 * m)) := by
      rw [mul_comm _ ((2 : ℝ) ^ m), mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have hE := Real.exp_pos (r ^ 2 / m)
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hE
    linarith
  have hsub : univ.filter (fun e : Fin m → Bool => r ≤ |(walkPosition e m : ℝ)|) ⊆
      univ.filter (fun e : Fin m → Bool => r ≤ (1 : ℝ) * (walkPosition e m : ℝ)) ∪
        univ.filter (fun e : Fin m → Bool => r ≤ (-1 : ℝ) * (walkPosition e m : ℝ)) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢
    rcases le_abs'.mp he with h | h
    · right; linarith
    · left; linarith
  calc ((univ.filter (fun e : Fin m → Bool => r ≤ |(walkPosition e m : ℝ)|)).card : ℝ) / 2 ^ m
      ≤ (((univ.filter (fun e : Fin m → Bool => r ≤ (1 : ℝ) * (walkPosition e m : ℝ))).card : ℝ) +
          ((univ.filter (fun e : Fin m → Bool =>
            r ≤ (-1 : ℝ) * (walkPosition e m : ℝ))).card : ℝ)) / 2 ^ m := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ = ((univ.filter (fun e : Fin m → Bool => r ≤ (1 : ℝ) * (walkPosition e m : ℝ))).card : ℝ) /
          2 ^ m + ((univ.filter (fun e : Fin m → Bool =>
            r ≤ (-1 : ℝ) * (walkPosition e m : ℝ))).card : ℝ) / 2 ^ m := add_div _ _ _
    _ ≤ Real.exp (-(r ^ 2) / (2 * m)) + Real.exp (-(r ^ 2) / (2 * m)) :=
        add_le_add (hside 1 (by norm_num)) (hside (-1) (by norm_num))
    _ = 2 * Real.exp (-(r ^ 2) / (2 * m)) := by ring

end RandomWalk

end
