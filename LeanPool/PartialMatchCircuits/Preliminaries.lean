/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.PartialMatchCircuits.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Preliminaries: Entropy, Binomial Bounds, Probabilistic Covering, and Calculus

This module formalizes the foundational tools used throughout the proof of Theorem 1
(affirmative resolution of Question 12.28 of Ye, `arXiv:2612.05835v1`):

1. **Entropy and auxiliary functions**: the two-variable binary entropy `h2 u v` (`h(u, v)`),
   binary entropy `binEnt x` (`h(x)`), and the Fredman–Volper exponent function `lamS s r`
   (`λ_s(r)`).
2. **Binomial-entropy bounds**: `(u + 1)⁻¹ * 2^(h(u, v)) ≤ C(u, v) ≤ 2^(h(u, v))`.
3. **Probabilistic covering**: finite counting form of the Stein–Lovász union bound.
4. **Calculus of `fvPsi`, `lamS`, and `h2`**: strict monotonicity of `ψ`, unimodality and peak
   of `s ↦ λ_s(r)`, monotonicity and concavity of `u ↦ h(u, v)`, and the weighted discrete
   Hölder inequality used in Proposition 1.
-/

@[expose] public section

namespace Ye2612

/-! ## Entropy and Auxiliary Functions -/

/-- Two-variable binary entropy `h(u, v) = u log₂ u - v log₂ v - (u - v) log₂ (u - v)`,
with the convention `0 log₂ 0 = 0` (inherited from Mathlib's `Real.log 0 = 0`). -/
noncomputable def h2 (u v : ℝ) : ℝ :=
  u * Real.logb 2 u - v * Real.logb 2 v - (u - v) * Real.logb 2 (u - v)

/-- Binary entropy `h(x) = h(1, x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ := h2 1 x

/-- Fredman–Volper left-degree exponent `λ_s(r) = h(s) - h(s + r, s)`. -/
noncomputable def lamS (s r : ℝ) : ℝ := binEnt s - h2 (s + r) s

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma h2_zero_right (u : ℝ) : h2 u 0 = 0 := by
  simp [h2]

lemma h2_self (u : ℝ) : h2 u u = 0 := by
  simp [h2]

lemma binEnt_eq (x : ℝ) :
    binEnt x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  simp [binEnt, h2]

lemma lamS_eq (s r : ℝ) :
    lamS s r = -(1 - s) * Real.logb 2 (1 - s) - (s + r) * Real.logb 2 (s + r) +
      r * Real.logb 2 r := by
  have hsub : s + r - s = r := by ring
  simp only [lamS, binEnt_eq, h2, hsub]
  ring

/-- Homogeneity of `h(u, v)`: `h(c u, c v) = c · h(u, v)` for `c > 0` and `0 ≤ v ≤ u`. -/
lemma h2_mul_pos {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (hc : 0 < c) :
    h2 (c * u) (c * v) = c * h2 u v := by
  by_cases hv0 : v = 0
  · subst hv0; simp [h2]
  by_cases hvu_eq : v = u
  · subst hvu_eq; simp [h2]
  have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have huv_pos : 0 < u - v := sub_pos.mpr (lt_of_le_of_ne hvu hvu_eq)
  have hu_pos : 0 < u := lt_trans hv_pos (lt_of_le_of_ne hvu hvu_eq)
  have hsub : c * u - c * v = c * (u - v) := by ring
  unfold h2
  rw [hsub,
    Real.logb_mul hc.ne' hu_pos.ne',
    Real.logb_mul hc.ne' hv_pos.ne',
    Real.logb_mul hc.ne' huv_pos.ne']
  ring

/-- At the midpoint, `h(2a, a) = 2a` for every `a > 0`. -/
lemma h2_double {a : ℝ} (ha : 0 < a) : h2 (2 * a) a = 2 * a := by
  have h1 : h2 (2 * a) (a * 1) = a * h2 2 1 := by
    rw [mul_comm 2 a]
    exact h2_mul_pos (by norm_num) (by norm_num) (by norm_num) ha
  simp only [mul_one] at h1
  rw [h1]
  have h21 : h2 2 1 = 2 := by
    unfold h2
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    norm_num [hlog2]
  rw [h21]; ring

/-- Value of `λ_s(r)` at its peak `s = (1 - r) / 2`. -/
lemma lamS_peak {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    lamS ((1 - r) / 2) r = 1 + r - fvPsi r := by
  have h1 : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
  have h2_eq : (1 - r) / 2 + r = (1 + r) / 2 := by ring
  rw [lamS_eq, h1, h2_eq]
  have h1r : (0 : ℝ) < 1 + r := by linarith
  rw [Real.logb_div h1r.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.logb_self_eq_one (by norm_num)]
  unfold fvPsi
  ring

/-! ## Standard Fact 1: Binomial-Entropy Bounds -/

private lemma binom_term_pos_prob {u v : ℕ} (hv : 0 < v) (hvu : v < u) :
    ((v : ℝ) / u) ^ v * (1 - (v : ℝ) / u) ^ (u - v) = (2 : ℝ) ^ (-h2 u v) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_trans hv hvu)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have huv_pos : (0 : ℝ) < (u : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hvu)
  have h1sub : (1 : ℝ) - (v : ℝ) / u = ((u : ℝ) - v) / u := by field_simp
  rw [h1sub]
  have hpos1 : (0 : ℝ) < ((v : ℝ) / u) ^ v * (((u : ℝ) - v) / u) ^ (u - v) := by positivity
  have hlog : Real.logb 2 (((v : ℝ) / u) ^ v * (((u : ℝ) - v) / u) ^ (u - v)) = -h2 u v := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow,
      Real.logb_div hv_pos.ne' hu_pos.ne',
      Real.logb_div huv_pos.ne' hu_pos.ne']
    have hcast : ((u - v : ℕ) : ℝ) = (u : ℝ) - v := Nat.cast_sub (le_of_lt hvu)
    rw [hcast]
    unfold h2
    ring
  rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) hpos1]

/-- Upper binomial-entropy bound: `C(u, v) ≤ 2^(h(u, v))` for all `0 ≤ v ≤ u`. -/
theorem choose_le_two_rpow_h2 {u v : ℕ} (hvu : v ≤ u) :
    (u.choose v : ℝ) ≤ (2 : ℝ) ^ h2 u v := by
  rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv_pos
  · simp [h2]
  rcases eq_or_lt_of_le hvu with rfl | hvu_lt
  · simp [h2]
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_trans hv_pos hvu_lt)
  set p : ℝ := (v : ℝ) / u
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    rw [sub_nonneg, div_le_one hu_pos]; exact Nat.cast_le.mpr hvu
  have hsum : ∑ j ∈ Finset.range (u + 1), (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) = 1 := by
    have h := add_pow p (1 - p) u
    have hp_sum : p + (1 - p) = 1 := by ring
    rw [hp_sum, one_pow] at h
    calc ∑ j ∈ Finset.range (u + 1), (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j)
        = ∑ m ∈ Finset.range (u + 1), p ^ m * (1 - p) ^ (u - m) * (u.choose m : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := h.symm
  have hle : (u.choose v : ℝ) * p ^ v * (1 - p) ^ (u - v) ≤ 1 := by
    have hsingle : (u.choose v : ℝ) * p ^ v * (1 - p) ^ (u - v) ≤
        ∑ j ∈ Finset.range (u + 1), (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) :=
      Finset.single_le_sum (f := fun j => (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j))
        (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
          (pow_nonneg hp1 _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hvu))
    linarith
  have hprob : p ^ v * (1 - p) ^ (u - v) = (2 : ℝ) ^ (-h2 u v) :=
    binom_term_pos_prob hv_pos hvu_lt
  rw [mul_assoc, hprob] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (h2 u v))
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
    mul_one, one_mul] at hmul
  exact hmul

private lemma binom_term_step_le {u v j : ℕ} (hvu : v < u) (hj : j < v) :
    let p : ℝ := (v : ℝ) / u
    (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) ≤
      (u.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (u - (j + 1)) := by
  intro p
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (lt_trans hj hvu))
  have hju : j < u := lt_trans hj hvu
  have h1sub : 1 - p = ((u : ℝ) - v) / u := by dsimp [p]; field_simp
  have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
  have hpow_q : (1 - p) ^ (u - j) = (1 - p) ^ (u - (j + 1)) * (1 - p) := by
    have hidx : u - j = (u - (j + 1)) + 1 := by omega
    rw [hidx, pow_succ]
  have hchoose_nat : (j + 1) * u.choose (j + 1) = (u - j) * u.choose j := by
    have h := Nat.choose_succ_right_eq u j
    linarith
  have hchoose : ((j : ℝ) + 1) * (u.choose (j + 1) : ℝ) = ((u : ℝ) - j) * (u.choose j : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hchoose_nat
    push_cast [Nat.cast_sub (le_of_lt hju)] at h
    exact h
  have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnonneg : (0 : ℝ) ≤ p ^ j * (1 - p) ^ (u - (j + 1)) := by
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ 1 - p := by
      rw [h1sub]
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hvu.le)) hu_pos.le
    positivity
  rw [hpow_p, hpow_q]
  have hlhs : (u.choose j : ℝ) * p ^ j * ((1 - p) ^ (u - (j + 1)) * (1 - p)) =
      ((u.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (u - (j + 1))) := by ring
  have hrhs : (u.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (u - (j + 1)) =
      ((u.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (u - (j + 1))) := by ring
  rw [hlhs, hrhs]
  apply mul_le_mul_of_nonneg_right _ hnonneg
  rw [← mul_le_mul_iff_right₀ hjp]
  have h1 : ((j : ℝ) + 1) * ((u.choose (j + 1) : ℝ) * p) =
      (((j : ℝ) + 1) * (u.choose (j + 1) : ℝ)) * p := by ring
  rw [h1, hchoose, h1sub]
  dsimp [p]
  have hkey : ((u : ℝ) - v) * ((j : ℝ) + 1) ≤ ((u : ℝ) - j) * (v : ℝ) := by
    have hle1 : (j : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hj
    have hv_le : (v : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr (le_of_lt hvu)
    nlinarith
  have h2 : ((j : ℝ) + 1) * ((u.choose j : ℝ) * (((u : ℝ) - v) / u)) =
      ((u.choose j : ℝ) / u) * (((u : ℝ) - v) * ((j : ℝ) + 1)) := by ring
  have h3 : ((u : ℝ) - j) * (u.choose j : ℝ) * ((v : ℝ) / u) =
      ((u.choose j : ℝ) / u) * (((u : ℝ) - j) * (v : ℝ)) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

private lemma binom_term_step_ge {u v j : ℕ} (hv : 0 < v) (hvu : v < u) (hj : v ≤ j) (hju : j < u) :
    let p : ℝ := (v : ℝ) / u
    (u.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (u - (j + 1)) ≤
      (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j) := by
  intro p
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_trans hv hvu)
  have h1sub : 1 - p = ((u : ℝ) - v) / u := by dsimp [p]; field_simp
  have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
  have hpow_q : (1 - p) ^ (u - j) = (1 - p) ^ (u - (j + 1)) * (1 - p) := by
    have hidx : u - j = (u - (j + 1)) + 1 := by omega
    rw [hidx, pow_succ]
  have hchoose_nat : (j + 1) * u.choose (j + 1) = (u - j) * u.choose j := by
    have h := Nat.choose_succ_right_eq u j
    linarith
  have hchoose : ((j : ℝ) + 1) * (u.choose (j + 1) : ℝ) = ((u : ℝ) - j) * (u.choose j : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hchoose_nat
    push_cast [Nat.cast_sub (le_of_lt hju)] at h
    exact h
  have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hnonneg : (0 : ℝ) ≤ p ^ j * (1 - p) ^ (u - (j + 1)) := by
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ 1 - p := by
      rw [h1sub]
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hvu.le)) hu_pos.le
    positivity
  rw [hpow_p, hpow_q]
  have hlhs : (u.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (u - (j + 1)) =
      ((u.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (u - (j + 1))) := by ring
  have hrhs : (u.choose j : ℝ) * p ^ j * ((1 - p) ^ (u - (j + 1)) * (1 - p)) =
      ((u.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (u - (j + 1))) := by ring
  rw [hlhs, hrhs]
  apply mul_le_mul_of_nonneg_right _ hnonneg
  rw [← mul_le_mul_iff_right₀ hjp]
  have h1 : ((j : ℝ) + 1) * ((u.choose (j + 1) : ℝ) * p) =
      (((j : ℝ) + 1) * (u.choose (j + 1) : ℝ)) * p := by ring
  rw [h1, hchoose, h1sub]
  dsimp [p]
  have hkey : ((u : ℝ) - j) * (v : ℝ) ≤ ((u : ℝ) - v) * ((j : ℝ) + 1) := by
    have hle1 : (v : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hv_le : (v : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr (le_of_lt hvu)
    nlinarith
  have h2 : ((u : ℝ) - j) * (u.choose j : ℝ) * ((v : ℝ) / u) =
      ((u.choose j : ℝ) / u) * (((u : ℝ) - j) * (v : ℝ)) := by ring
  have h3 : ((j : ℝ) + 1) * ((u.choose j : ℝ) * (((u : ℝ) - v) / u)) =
      ((u.choose j : ℝ) / u) * (((u : ℝ) - v) * ((j : ℝ) + 1)) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

/-- Lower binomial-entropy bound: `2^(h(u, v)) / (u + 1) ≤ C(u, v)` for all `0 ≤ v ≤ u`. -/
theorem two_rpow_h2_div_le_choose {u v : ℕ} (hvu : v ≤ u) :
    (2 : ℝ) ^ h2 u v / (u + 1 : ℝ) ≤ (u.choose v : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv_pos
  · simp only [Nat.cast_zero, h2_zero_right, Real.rpow_zero, Nat.choose_zero_right, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
  rcases eq_or_lt_of_le hvu with hvu_eq | hvu_lt
  · rw [hvu_eq]
    simp only [h2_self, Real.rpow_zero, Nat.choose_self, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
  set p : ℝ := (v : ℝ) / u
  let a : ℕ → ℝ := fun j => (u.choose j : ℝ) * p ^ j * (1 - p) ^ (u - j)
  have hmax : ∀ j ≤ u, a j ≤ a v := by
    intro j hju
    rcases le_total j v with hjv | hvj
    · have hstep_up : ∀ d : ℕ, j + d ≤ v → a j ≤ a (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have hlt : j + d < v := by omega
          exact le_trans (ih (by omega)) (binom_term_step_le hvu_lt hlt)
      have h := hstep_up (v - j) (by omega)
      rwa [Nat.add_sub_of_le hjv] at h
    · have hstep_dn : ∀ d : ℕ, v + d ≤ u → a (v + d) ≤ a v := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have hlt : v + d < u := by omega
          exact le_trans (binom_term_step_ge (j := v + d) hv_pos hvu_lt (Nat.le_add_right v d) hlt)
            (ih (by omega))
      have h := hstep_dn (j - v) (by omega)
      rwa [Nat.add_sub_of_le hvj] at h
  have hsum : ∑ j ∈ Finset.range (u + 1), a j = 1 := by
    have h := add_pow p (1 - p) u
    have hp_sum : p + (1 - p) = 1 := by ring
    rw [hp_sum, one_pow] at h
    calc ∑ j ∈ Finset.range (u + 1), a j
        = ∑ m ∈ Finset.range (u + 1), p ^ m * (1 - p) ^ (u - m) * (u.choose m : ℝ) :=
          Finset.sum_congr rfl fun j _ => by dsimp [a]; ring
      _ = 1 := h.symm
  have h1 : (1 : ℝ) ≤ ((u : ℝ) + 1) * a v := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (u + 1), a j := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (u + 1), a v :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((u : ℝ) + 1) * a v := by simp [Finset.sum_const]
  have hprob : p ^ v * (1 - p) ^ (u - v) = (2 : ℝ) ^ (-h2 u v) :=
    binom_term_pos_prob hv_pos hvu_lt
  have ha_v : a v = (u.choose v : ℝ) * (2 : ℝ) ^ (-h2 u v) := by
    dsimp [a]; rw [mul_assoc, hprob]
  rw [ha_v] at h1
  have hdiv : (1 : ℝ) / ((u : ℝ) + 1) ≤ (u.choose v : ℝ) * (2 : ℝ) ^ (-h2 u v) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (u : ℝ) + 1)]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (h2 u v))
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
    mul_one, one_div_mul_eq_div] at hmul
  exact hmul

/-! ## Standard Fact 2: Probabilistic Covering (Stein–Lovász Union Bound) -/

/-- Elementary bound `ln 2 < 1`. -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

/-- Elementary bound `ln 3 < 2`. -/
lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

/-- Finite counting form of the probabilistic covering lemma: if each element of `α` is covered
by at least a `q`-fraction of `β`, and `|α| * (1 - q)^M < 1`, then some `M`-tuple in `β` covers
all of `α`. -/
theorem exists_cover_of_pow_lt_one
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (cov : β → α → Prop) [DecidableRel cov]
    {q : ℝ}
    (hcov : ∀ u : α, q * (Fintype.card β : ℝ) ≤ ((Finset.univ.filter (fun v => cov v u)).card : ℝ))
    {M : ℕ} (hM : (Fintype.card α : ℝ) * (1 - q) ^ M < 1) :
    ∃ f : Fin M → β, ∀ u : α, ∃ i : Fin M, cov (f i) u := by
  classical
  set bad : Finset (Fin M → β) :=
    Finset.univ.filter (fun f => ∃ u : α, ∀ i : Fin M, ¬cov (f i) u)
  have hsub : bad ⊆ Finset.univ.biUnion (fun u : α =>
      Finset.univ.filter (fun f : Fin M → β => ∀ i : Fin M, ¬cov (f i) u)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rcases hf.2 with ⟨u, hu⟩
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ f,
      hu⟩⟩
  have hcard_u : ∀ u : α,
      ((Finset.univ.filter (fun f : Fin M → β => ∀ i : Fin M, ¬cov (f i) u)).card : ℝ) ≤
        (1 - q) ^ M * (Fintype.card β : ℝ) ^ M := by
    intro u
    let S_u : Finset β := Finset.univ.filter (fun v => ¬cov v u)
    have hfilt : Finset.univ.filter (fun f : Fin M → β => ∀ i : Fin M, ¬cov (f i) u) =
        Fintype.piFinset (fun _ : Fin M => S_u) := by
      ext f
      simp [S_u, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset_const]
    have hcomp : (S_u.card : ℝ) + ((Finset.univ.filter (fun v => cov v u)).card : ℝ) =
        (Fintype.card β : ℝ) := by
      have hdisj : Disjoint S_u (Finset.univ.filter (fun v => cov v u)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
      have hunion : S_u ∪ Finset.univ.filter (fun v => cov v u) = Finset.univ := by
        ext v; by_cases h : cov v u <;> simp [S_u, h]
      have hnat : S_u.card + (Finset.univ.filter (fun v => cov v u)).card = Fintype.card β := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      exact_mod_cast hnat
    have hSu_le : (S_u.card : ℝ) ≤ (1 - q) * (Fintype.card β : ℝ) := by
      linarith [hcov u]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg S_u.card) hSu_le M
    push_cast
    rw [mul_pow] at hpow
    exact hpow
  have hbad_lt : (bad.card : ℝ) < (Fintype.card (Fin M → β) : ℝ) := by
    have hB_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ M :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) M
    calc (bad.card : ℝ)
        ≤ ((Finset.univ.biUnion (fun u : α =>
            Finset.univ.filter (fun f : Fin M → β => ∀ i : Fin M, ¬cov (f i) u))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ u : α, ((Finset.univ.filter (fun f : Fin M → β => ∀ i : Fin M, ¬cov
        (f i) u)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _u : α, (1 - q) ^ M * (Fintype.card β : ℝ) ^ M :=
          Finset.sum_le_sum fun u _ => hcard_u u
      _ = ((Fintype.card α : ℝ) * (1 - q) ^ M) * (Fintype.card β : ℝ) ^ M := by
          simp [Finset.sum_const, mul_assoc]
      _ < 1 * (Fintype.card β : ℝ) ^ M := mul_lt_mul_of_pos_right hM hB_pos
      _ = (Fintype.card (Fin M → β) : ℝ) := by
          simp [Fintype.card_fin]
  have hbad_ne : bad ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := Finset.univ)
    (by exact_mod_cast hbad_lt)
  refine ⟨f, fun u => ?_⟩
  by_contra h
  push Not at h
  exact hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ f, u, h⟩)

/-- Exponential-form probabilistic covering lemma: if each `u : α` is covered by at least a
`q`-fraction of `β` (`q > 0`), `|α| > 0`, and `ln |α| < q * M`, then some `M`-tuple in `β`
covers all of `α`. -/
theorem exists_cover_of_log_lt
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (cov : β → α → Prop) [DecidableRel cov]
    {q : ℝ} (_hq0 : 0 < q)
    (hcov : ∀ u : α, q * (Fintype.card β : ℝ) ≤ ((Finset.univ.filter (fun v => cov v u)).card : ℝ))
    {M : ℕ} (hα : 0 < Fintype.card α) (hM : Real.log (Fintype.card α : ℝ) < q * (M : ℝ)) :
    ∃ f : Fin M → β, ∀ u : α, ∃ i : Fin M, cov (f i) u := by
  have hq1 : q ≤ 1 := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp hα
    have h1 := hcov u
    have h2 : ((Finset.univ.filter (fun v => cov v u)).card : ℝ) ≤ (Fintype.card β : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hB : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hexp : 1 - q ≤ Real.exp (-q) := by
    have h := Real.add_one_le_exp (-q)
    linarith
  have hpow : (1 - q) ^ M ≤ Real.exp (-q * (M : ℝ)) := by
    calc (1 - q) ^ M ≤ (Real.exp (-q)) ^ M := pow_le_pow_left₀ h1mq hexp M
      _ = Real.exp ((M : ℝ) * (-q)) := (Real.exp_nat_mul (-q) M).symm
      _ = Real.exp (-q * (M : ℝ)) := by ring_nf
  have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hα
  have hlt : (Fintype.card α : ℝ) * (1 - q) ^ M < 1 := by
    calc (Fintype.card α : ℝ) * (1 - q) ^ M
        ≤ (Fintype.card α : ℝ) * Real.exp (-q * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hα_pos.le
      _ = Real.exp (Real.log (Fintype.card α : ℝ) - q * (M : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log hα_pos, div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (sub_neg.mpr hM)
      _ = 1 := Real.exp_zero
  exact exists_cover_of_pow_lt_one cov hcov hlt

/-! ## Standard Fact 3: Calculus of `fvPsi`, `lamS`, and `h2` -/

/-- Helper derivative: `d/dt (t * log₂ t) = log₂ t + 1 / ln 2` for `t > 0`. -/
private lemma hasDerivAt_mul_logb {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => x * Real.logb 2 x) (Real.logb 2 t + (Real.log 2)⁻¹) t := by
  have hlog : HasDerivAt (fun x => Real.logb 2 x) ((t * Real.log 2)⁻¹) t := by
    unfold Real.logb
    simpa [div_eq_mul_inv, mul_comm, mul_inv] using
      (Real.hasDerivAt_log ht.ne').div_const (Real.log 2)
  have hmul := (hasDerivAt_id t).mul hlog
  refine hmul.congr_deriv ?_
  simp only [id_eq, one_mul]
  field_simp [ht.ne', log2_pos.ne']

/-- Derivative of `fvPsi`: `ψ'(t) = log₂((1 + t) / t)` on `(0, ∞)`. -/
lemma hasDerivAt_fvPsi {t : ℝ} (ht : 0 < t) :
    HasDerivAt fvPsi (Real.logb 2 ((1 + t) / t)) t := by
  have h1t : 0 < 1 + t := by linarith
  have h1 : HasDerivAt (fun x => (1 + x) * Real.logb 2 (1 + x))
      (Real.logb 2 (1 + t) + (Real.log 2)⁻¹) t := by
    have hcomp := (hasDerivAt_mul_logb h1t).comp t ((hasDerivAt_id t).const_add 1)
    simpa [Function.comp_def] using hcomp
  have h2 := hasDerivAt_mul_logb ht
  have hsub := h1.sub h2
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by rfl)).congr_deriv ?_
  rw [Real.logb_div h1t.ne' ht.ne']
  ring

/-- `fvPsi` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_fvPsi : StrictMonoOn fvPsi (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro t ht
    exact (hasDerivAt_fvPsi ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_fvPsi ht).deriv]
    have hgt : 1 < (1 + t) / t := by
      rw [one_lt_div ht]; linarith
    exact Real.logb_pos (by norm_num) hgt

lemma fvPsi_one : fvPsi 1 = 2 := by
  unfold fvPsi
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num [hlog2]

/-- If `0 < t` and `ψ(t) < 1`, then `t < γ_FV`. -/
theorem lt_gammaFV_of_fvPsi_lt_one {t : ℝ} (ht : 0 < t) (hψ : fvPsi t < 1) :
    t < gammaFV := by
  have hcont : ContinuousAt fvPsi t := (hasDerivAt_fvPsi ht).continuousAt
  have hnhds : ∀ᶠ x in nhds t, fvPsi x < 1 :=
    hcont.eventually (gt_mem_nhds hψ)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε_pos, hε⟩ := hnhds
  set t₁ : ℝ := t + ε / 2
  have ht1_gt : t < t₁ := by dsimp [t₁]; linarith
  have ht1_pos : 0 < t₁ := lt_trans ht ht1_gt
  have hψ1 : fvPsi t₁ < 1 := by
    apply hε
    rw [Real.dist_eq]
    have : t₁ - t = ε / 2 := by dsimp [t₁]; ring
    rw [this, abs_of_pos (by linarith)]
    linarith
  have hne : ({x : ℝ | 0 < x ∧ 1 ≤ fvPsi x}).Nonempty :=
    ⟨1, by norm_num, by rw [fvPsi_one]; norm_num⟩
  have hlb : t₁ ≤ gammaFV := by
    apply le_csInf hne
    intro x ⟨hx_pos, hx_ge⟩
    by_contra hlt
    push Not at hlt
    have := strictMonoOn_fvPsi hx_pos ht1_pos hlt
    linarith
  exact lt_of_lt_of_le ht1_gt hlb

/-- `1 + r - ψ(r) > 0` for all `r ∈ (0, 1)`. -/
theorem one_add_sub_fvPsi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 1 + r - fvPsi r := by
  let f : ℝ → ℝ := fun x => 1 + x - fvPsi x
  have hanti : StrictAntiOn f (Set.Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    · intro x hx
      have h := ((hasDerivAt_id x).const_add 1).sub (hasDerivAt_fvPsi hx.1)
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hd : HasDerivAt f (1 - Real.logb 2 ((1 + x) / x)) x :=
        ((hasDerivAt_id x).const_add 1).sub (hasDerivAt_fvPsi hx.1)
      rw [hd.deriv]
      have hgt : 2 < (1 + x) / x := by
        rw [lt_div_iff₀ hx.1]; linarith [hx.2]
      have hlog : 1 < Real.logb 2 ((1 + x) / x) :=
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ < Real.logb 2 ((1 + x) / x) := Real.logb_lt_logb (by norm_num) (by norm_num) hgt
      linarith
  have hval : f 1 = 0 := by dsimp [f]; rw [fvPsi_one]; ring
  rw [← hval]
  exact hanti ⟨hr0, hr1.le⟩ ⟨by norm_num, le_rfl⟩ hr1

/-- Derivative of `s ↦ λ_s(r)` is `log₂((1 - s) / (s + r))`. -/
lemma hasDerivAt_lamS {s r : ℝ} (hs0 : 0 < s) (hr0 : 0 < r) (hsr : s + r < 1) :
    HasDerivAt (fun x => lamS x r) (Real.logb 2 ((1 - s) / (s + r))) s := by
  have h1s : 0 < 1 - s := by linarith
  have hsr_pos : 0 < s + r := by linarith
  have hA : HasDerivAt (fun x => (1 - x) * Real.logb 2 (1 - x))
      (-(Real.logb 2 (1 - s) + (Real.log 2)⁻¹)) s := by
    have hcomp := (hasDerivAt_mul_logb h1s).comp s ((hasDerivAt_id s).const_sub 1)
    simpa [Function.comp_def] using hcomp
  have hB : HasDerivAt (fun x => (x + r) * Real.logb 2 (x + r))
      (Real.logb 2 (s + r) + (Real.log 2)⁻¹) s := by
    have hcomp := (hasDerivAt_mul_logb hsr_pos).comp s ((hasDerivAt_id s).add_const r)
    simpa [Function.comp_def] using hcomp
  have hC : HasDerivAt (fun x => -(1 - x) * Real.logb 2 (1 - x) - (x + r) * Real.logb 2 (x + r) +
      r * Real.logb 2 r) (Real.logb 2 ((1 - s) / (s + r))) s := by
    have hcomb := ((hA.neg).sub hB).add_const (r * Real.logb 2 r)
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, Pi.neg_apply]; ring)).congr_deriv ?_
    rw [Real.logb_div h1s.ne' hsr_pos.ne']; ring
  exact hC.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => lamS_eq x r)

/-- `s ↦ λ_s(r)` is monotone increasing on `(0, (1 - r)/2]`. -/
theorem lamS_mono_left {r s₁ s₂ : ℝ} (hr0 : 0 < r) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ (1 - r) / 2) : lamS s₁ r ≤ lamS s₂ r := by
  have hr1 : r < 1 := by linarith
  have hmono : MonotoneOn (fun x => lamS x r) (Set.Ioc 0 ((1 - r) / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 ((1 - r) / 2))
    · intro x hx
      exact (hasDerivAt_lamS hx.1 hr0 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_lamS hx.1 hr0 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_lamS hx.1 hr0 (by linarith [hx.2])).deriv]
      have hge : 1 ≤ (1 - x) / (x + r) := by
        rw [one_le_div (by linarith [hx.1])]; linarith [hx.2]
      exact Real.logb_nonneg (by norm_num) hge
  exact hmono ⟨hs₁, le_trans h12 hs₂⟩ ⟨lt_of_lt_of_le hs₁ h12, hs₂⟩ h12

/-- `s ↦ λ_s(r)` is monotone decreasing on `[(1 - r)/2, 1 - r)`. -/
theorem lamS_anti_right {r s₁ s₂ : ℝ} (hr0 : 0 < r) (hs₁ : (1 - r) / 2 ≤ s₁) (h12 : s₁ ≤ s₂)
    (hs₂ : s₂ < 1 - r) : lamS s₂ r ≤ lamS s₁ r := by
  have hr1 : r < 1 := by linarith
  have hmid_pos : 0 < (1 - r) / 2 := by linarith
  have hanti : AntitoneOn (fun x => lamS x r) (Set.Ico ((1 - r) / 2) (1 - r)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico ((1 - r) / 2) (1 - r))
    · intro x hx
      have h := hasDerivAt_lamS (lt_of_lt_of_le hmid_pos hx.1) hr0 (by linarith [hx.2])
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h := hasDerivAt_lamS (lt_trans hmid_pos hx.1) hr0 (by linarith [hx.2])
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hasDerivAt_lamS (lt_trans hmid_pos hx.1) hr0 (by linarith [hx.2])).deriv]
      have hle : (1 - x) / (x + r) ≤ 1 := by
        rw [div_le_one (by linarith [hx.1, hmid_pos])]; linarith [hx.1]
      have hpos : 0 < (1 - x) / (x + r) := div_pos (by linarith [hx.2]) (by linarith [hx.1,
        hmid_pos])
      exact Real.logb_nonpos (by norm_num) hpos.le hle
  exact hanti ⟨hs₁, lt_of_le_of_lt h12 hs₂⟩ ⟨le_trans hs₁ h12, hs₂⟩ h12

/-- Peak bound: `λ_s(r) ≤ 1 + r - ψ(r)` for all `s, r > 0` with `s + r < 1`. -/
theorem lamS_le_peak {s r : ℝ} (hs0 : 0 < s) (hr0 : 0 < r) (hsr : s + r < 1) :
    lamS s r ≤ 1 + r - fvPsi r := by
  have hr1 : r < 1 := by linarith
  rw [← lamS_peak hr0 hr1]
  rcases le_total s ((1 - r) / 2) with hle | hge
  · exact lamS_mono_left hr0 hs0 hle le_rfl
  · exact lamS_anti_right hr0 le_rfl hge (by linarith)

/-- First derivative of `u ↦ h(u, v)` on `(v, ∞)` is `log₂(u / (u - v))`. -/
lemma hasDerivAt_h2_left {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    HasDerivAt (fun x => h2 x v) (Real.logb 2 (u / (u - v))) u := by
  have hu : 0 < u := lt_trans hv hvu
  have huv : 0 < u - v := sub_pos.mpr hvu
  have h1 := hasDerivAt_mul_logb hu
  have h2_d : HasDerivAt (fun x => (x - v) * Real.logb 2 (x - v))
      (Real.logb 2 (u - v) + (Real.log 2)⁻¹) u := by
    have hcomp := (hasDerivAt_mul_logb huv).comp u ((hasDerivAt_id u).sub_const v)
    simpa [Function.comp_def] using hcomp
  have hcomb := (h1.sub_const (v * Real.logb 2 v)).sub h2_d
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by rfl)).congr_deriv ?_
  rw [Real.logb_div hu.ne' huv.ne']
  ring

/-- `u ↦ h(u, v)` is monotone increasing on `[v, ∞)` for `v > 0`. -/
theorem monotoneOn_h2_left {v : ℝ} (hv : 0 < v) :
    MonotoneOn (fun u => h2 u v) (Set.Ici v) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici v)
  · intro u hu
    have hcont1 : ContinuousAt (fun x => x * Real.logb 2 x) u := by
      unfold Real.logb
      have : (fun x => x * (Real.log x / Real.log 2)) = fun x => (x * Real.log x) / Real.log 2 := by
        ext x; ring
      rw [this]
      exact (Real.continuous_mul_log.continuousAt).div_const _
    have hcont2 : ContinuousAt (fun x => (x - v) * Real.logb 2 (x - v)) u := by
      unfold Real.logb
      have : (fun x => (x - v) * (Real.log (x - v) / Real.log 2)) =
          fun x => ((x - v) * Real.log (x - v)) / Real.log 2 := by
        ext x; ring
      rw [this]
      exact (Real.continuous_mul_log.comp
        (continuous_id.sub continuous_const)).continuousAt.div_const _
    exact ((hcont1.sub continuousAt_const).sub hcont2).continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_h2_left hv hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hasDerivAt_h2_left hv hu).deriv]
    have hge : 1 ≤ u / (u - v) := by
      rw [one_le_div (sub_pos.mpr hu)]; linarith
    exact Real.logb_nonneg (by norm_num) hge

/-- `u ↦ -h(u, v)` is convex on `(v, ∞)` for `v > 0`. -/
theorem convexOn_neg_h2_left {v : ℝ} (hv : 0 < v) :
    ConvexOn ℝ (Set.Ioi v) (fun u => -h2 u v) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi v)
  · intro u hu
    exact (hasDerivAt_h2_left hv hu).neg.continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    exact (hasDerivAt_h2_left hv hu).neg.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hderiv_eq : deriv (fun x => -h2 x v) =ᶠ[nhds u] fun x => -Real.logb 2 (x / (x - v)) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact (hasDerivAt_h2_left hv hx).neg.deriv
    have hu_pos : 0 < u := lt_trans hv hu
    have huv_pos : 0 < u - v := sub_pos.mpr hu
    have hd_log : HasDerivAt (fun x => -Real.logb 2 (x / (x - v)))
        (v / (u * (u - v) * Real.log 2)) u := by
      have heq : (fun x => -Real.logb 2 (x / (x - v))) =ᶠ[nhds u]
          fun x => (Real.log (x - v) - Real.log x) / Real.log 2 := by
        filter_upwards [Ioi_mem_nhds hu] with x hx
        unfold Real.logb
        rw [Real.log_div (lt_trans hv hx).ne' (sub_pos.mpr hx).ne']
        ring
      have hd1 : HasDerivAt (fun x => Real.log (x - v)) ((u - v)⁻¹) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log huv_pos.ne').comp u
          ((hasDerivAt_id u).sub_const v)
      have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
      have hd3 := (hd1.sub hd2).div_const (Real.log 2)
      refine (hd3.congr_of_eventuallyEq heq).congr_deriv ?_
      field_simp [hu_pos.ne', huv_pos.ne', log2_pos.ne']
      ring
    exact (hd_log.congr_of_eventuallyEq hderiv_eq).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hderiv_eq : deriv (fun x => -h2 x v) =ᶠ[nhds u] fun x => -Real.logb 2 (x / (x - v)) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact (hasDerivAt_h2_left hv hx).neg.deriv
    have hu_pos : 0 < u := lt_trans hv hu
    have huv_pos : 0 < u - v := sub_pos.mpr hu
    have hd_log : HasDerivAt (fun x => -Real.logb 2 (x / (x - v)))
        (v / (u * (u - v) * Real.log 2)) u := by
      have heq : (fun x => -Real.logb 2 (x / (x - v))) =ᶠ[nhds u]
          fun x => (Real.log (x - v) - Real.log x) / Real.log 2 := by
        filter_upwards [Ioi_mem_nhds hu] with x hx
        unfold Real.logb
        rw [Real.log_div (lt_trans hv hx).ne' (sub_pos.mpr hx).ne']
        ring
      have hd1 : HasDerivAt (fun x => Real.log (x - v)) ((u - v)⁻¹) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log huv_pos.ne').comp u
          ((hasDerivAt_id u).sub_const v)
      have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
      have hd3 := (hd1.sub hd2).div_const (Real.log 2)
      refine (hd3.congr_of_eventuallyEq heq).congr_deriv ?_
      field_simp [hu_pos.ne', huv_pos.ne', log2_pos.ne']
      ring
    rw [Function.iterate_succ_apply', Function.iterate_one,
      (hd_log.congr_of_eventuallyEq hderiv_eq).deriv]
    have hlog2 := log2_pos
    positivity

/-- A convex function on `[a, b]` attains its maximum at one of the endpoints. -/
theorem convexOn_le_max_endpoints {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    f x ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with hab | hab
  · have hxa : x = a := le_antisymm (by linarith [hx.2]) hx.1
    rw [hxa]; exact le_max_left _ _
  set θ : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hθ1 : 0 ≤ 1 - θ := by
    rw [sub_nonneg, div_le_one hba]; linarith [hx.2]
  have hx_eq : (1 - θ) • a + θ • b = x := by
    simp only [smul_eq_mul, θ]
    field_simp [hba.ne']
    ring
  have hconv := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hθ1 hθ0 (by ring : (1 - θ) + θ = 1)
  rw [hx_eq] at hconv
  simp only [smul_eq_mul] at hconv
  calc f x ≤ (1 - θ) * f a + θ * f b := hconv
    _ ≤ (1 - θ) * max (f a) (f b) + θ * max (f a) (f b) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max (f a) (f b) := by ring

/-! ## Weighted Discrete Hölder Inequality -/

/-- Weighted discrete Hölder inequality for `τ ∈ [0, 1]` and nonnegative finite sequences:
`∑ f(i)^τ g(i)^(1 - τ) ≤ (∑ f(i))^τ (∑ g(i))^(1 - τ)`. -/
theorem finset_sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, (f i) ^ τ * (g i) ^ (1 - τ) ≤ (∑ i ∈ s, f i) ^ τ * (∑ i ∈ s, g i) ^ (1 - τ) := by
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, le_refl]
  rcases eq_or_lt_of_le hτ1 with rfl | hτ_lt
  · simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one, le_refl]
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
  set F : ℝ := ∑ i ∈ s, f i
  set G : ℝ := ∑ i ∈ s, g i
  have hF0 : 0 ≤ F := Finset.sum_nonneg hf
  have hG0 : 0 ≤ G := Finset.sum_nonneg hg
  rcases eq_or_lt_of_le hF0 with hFeq | hF_pos
  · have hfi : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hFeq.symm
    have hlhs : ∑ i ∈ s, (f i) ^ τ * (g i) ^ (1 - τ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hfi i hi, Real.zero_rpow hτ_pos.ne', zero_mul]
    rw [hlhs, ← hFeq, Real.zero_rpow hτ_pos.ne', zero_mul]
  rcases eq_or_lt_of_le hG0 with hGeq | hG_pos
  · have hgi : ∀ i ∈ s, g i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hGeq.symm
    have hlhs : ∑ i ∈ s, (f i) ^ τ * (g i) ^ (1 - τ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hgi i hi, Real.zero_rpow h1τ_pos.ne', mul_zero]
    rw [hlhs, ← hGeq, Real.zero_rpow h1τ_pos.ne', mul_zero]
  have hFG_pos : 0 < F ^ τ * G ^ (1 - τ) :=
    mul_pos (Real.rpow_pos_of_pos hF_pos τ) (Real.rpow_pos_of_pos hG_pos (1 - τ))
  rw [← div_le_one hFG_pos]
  calc (∑ i ∈ s, (f i) ^ τ * (g i) ^ (1 - τ)) / (F ^ τ * G ^ (1 - τ))
      = ∑ i ∈ s, (f i / F) ^ τ * (g i / G) ^ (1 - τ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.div_rpow (hf i hi) hF_pos.le, Real.div_rpow (hg i hi) hG_pos.le]
        ring
    _ ≤ ∑ i ∈ s, (τ * (f i / F) + (1 - τ) * (g i / G)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact Real.geom_mean_le_arith_mean2_weighted hτ0 h1τ_pos.le
          (div_nonneg (hf i hi) hF_pos.le) (div_nonneg (hg i hi) hG_pos.le) (by ring)
    _ = τ * (F / F) + (1 - τ) * (G / G) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
    _ = 1 := by rw [div_self hF_pos.ne', div_self hG_pos.ne']; ring

end Ye2612

end
