/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Piecewise
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Real-analysis lemmas used by the proof

Facts about `Real.exp`, `Real.log`, `Real.logb`, real powers, concave functions and limits along
`Filter.atTop`, used in the proof of the Campos–Griffiths–Morris–Sahasrabudhe theorem.

These lemmas mention nothing from this library and are candidates for Mathlib.
Some of these lemmas translate facts from L. C. Paulson's AFP entry *An Exponential
Improvement for Diagonal Ramsey*; each such lemma names the Isabelle fact it translates.

## Main declarations

* `CGMS.rpow_sub_one_ge_mul_log`
* `CGMS.exp_neg_two_mul_le_one_sub`
* `CGMS.eventually_all_geI0`
* `CGMS.eventually_all_geI1`
* `CGMS.tendsto_log_div_nat`
* `CGMS.tendsto_log_mul_rpow_neg`
* `CGMS.tendsto_nat_rpow_atTop`
* `CGMS.tendsto_nat_rpow_neg`
* `CGMS.exp_le_one_add_add_sq`
* `CGMS.one_add_rpow_le_exp`
* `CGMS.le_add_of_concaveOn_hasDerivAt`
* `CGMS.log_le_eight_mul_rpow_eighth`
* `CGMS.logb_div_le_of_pow_le`
* `CGMS.le_logb_div_of_pow_le`
* `CGMS.neg_le_logb_div_of_pow_le`
* `CGMS.logb_div_le_neg_of_pow_le`
* `CGMS.exp_le_two`
* `CGMS.eventually_ge_rpow`
* `CGMS.binEntropy_eq_mul_log_inv`
* `CGMS.log_choose_le_mul_binEntropy`

## References

* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

namespace CGMS

open Filter in
/-- **Convexity bound**: `t·log(5/4) ≤ (5/4)^t - 1` for every real `t`. -/
theorem rpow_sub_one_ge_mul_log (t : ℝ) : t * Real.log (5 / 4) ≤ (5 / 4 : ℝ) ^ t - 1 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 4), mul_comm]
  linarith [Real.add_one_le_exp (Real.log (5 / 4) * t)]


/-- **The key exponential inequality**, `exp(-2x) ≤ 1-x` for `0 ≤ x ≤ 1/2`.
Lean counterpart of a sub-step inside Isabelle's `Fact_D1_73` (`Big_Blue_
Steps.thy` lines 177–184). -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : (1 : ℝ) + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have h1pos : (0 : ℝ) < 1 + 2 * x := by linarith
  have hmul : (1 + 2 * x) * Real.exp (-2 * x) ≤ 1 := by
    have hstep := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-2 * x))
    calc (1 + 2 * x) * Real.exp (-2 * x) ≤ Real.exp (2 * x) * Real.exp (-2 * x) := hstep
      _ = Real.exp (2 * x + -2 * x) := by rw [← Real.exp_add]
      _ = 1 := by norm_num
  have h2 : Real.exp (-2 * x) ≤ 1 / (1 + 2 * x) := by
    rw [le_div_iff₀ h1pos]; linarith
  have h3 : (1 : ℝ) / (1 + 2 * x) ≤ 1 - x := by
    rw [div_le_iff₀ h1pos]
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  linarith


/-- **Bigness over an interval, transferred from the left endpoint.** Lean
counterpart of Isabelle's `eventually_all_geI0` (`Big_Blue_Steps.thy` lines
41–45). -/
theorem eventually_all_geI0 {P : ℝ → ℕ → Prop} {a b : ℝ} {L : ℕ}
    (h1 : ∀ᶠ l in Filter.atTop, P a l)
    (h2 : ∀ l x, P a l → a ≤ x → x ≤ b → L ≤ l → P x l) :
    ∀ᶠ l in Filter.atTop, ∀ x, a ≤ x ∧ x ≤ b → P x l := by
  filter_upwards [h1, Filter.eventually_ge_atTop L] with l hPl hLl x ⟨hax, hxb⟩
  exact h2 l x hPl hax hxb hLl


/-- **Bigness over an interval, transferred from the right endpoint.** Lean
counterpart of Isabelle's `eventually_all_geI1` (`Big_Blue_Steps.thy` lines
47–51). -/
theorem eventually_all_geI1 {P : ℝ → ℕ → Prop} {a b : ℝ} {L : ℕ}
    (h1 : ∀ᶠ l in Filter.atTop, P b l)
    (h2 : ∀ l x, P b l → a ≤ x → x ≤ b → L ≤ l → P x l) :
    ∀ᶠ l in Filter.atTop, ∀ x, a ≤ x ∧ x ≤ b → P x l := by
  filter_upwards [h1, Filter.eventually_ge_atTop L] with l hPl hLl x ⟨hax, hxb⟩
  exact h2 l x hPl hax hxb hLl

open Asymptotics Filter Topology in
/-- `log k * k ^ (-a)` tends to `0`, for `a > 0`. -/
theorem tendsto_log_mul_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => Real.log k * (k : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr (fun k => ?_)
  simp [Function.comp, Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

open Asymptotics Filter Topology in
/-- `log k / k` tends to `0`. -/
theorem tendsto_log_div_nat : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_log_mul_rpow_neg (a := 1) one_pos
  refine h.congr (fun k => ?_)
  simp [Real.rpow_neg_one, div_eq_mul_inv]

open Filter Finset Real Topology in
/-- `k ^ a` tends to infinity along the natural numbers, for `a > 0`. -/
theorem tendsto_nat_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

open Filter Finset Real Topology in
/-- `k ^ (-a)` tends to `0` along the natural numbers, for `a > 0`. -/
theorem tendsto_nat_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

open Filter Finset Real Topology in
/-- Quadratic upper bound `exp x ≤ 1 + x + x ^ 2` for `x ∈ [0, 1]`. -/
theorem exp_le_one_add_add_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.mp this).2
  linarith

open Filter Finset Real Topology in
/-- Exponential-power bound `(1 + e) ^ y ≤ exp (e * y)`. -/
theorem one_add_rpow_le_exp {e y : ℝ} (he : 0 ≤ e) (hy : 0 ≤ y) :
    (1 + e) ^ y ≤ Real.exp (e * y) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + e by linarith)
  nlinarith

/-- Tangent-line bound for a concave function. If `f` is concave on `[lo, hi]` and has derivative
`d` at `y0`, with `dlo ≤ d ≤ dhi` and `dlo ≤ 0 ≤ dhi`, then `f y ≤ f y0 + c` on `[lo, hi]`,
for any `c` at least `dhi * (hi - y0)` and `-dlo * (y0 - lo)`. -/
theorem le_add_of_concaveOn_hasDerivAt {f : ℝ → ℝ} {lo hi y y0 d dlo dhi c : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc lo hi) f) (hd : HasDerivAt f d y0) (hy0 : y0 ∈ Set.Icc lo hi)
    (hy : y ∈ Set.Icc lo hi) (hlo : dlo ≤ d) (hhi : d ≤ dhi) (h0lo : dlo ≤ 0) (h0hi : 0 ≤ dhi)
    (hc₁ : dhi * (hi - y0) ≤ c) (hc₂ : -dlo * (y0 - lo) ≤ c) : f y ≤ f y0 + c := by
  rcases lt_trichotomy y0 y with h | rfl | h
  · have := hf.slope_le_of_hasDerivAt hy0 hy h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    nlinarith [mul_le_mul_of_nonneg_right hhi (sub_nonneg.2 h.le),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 y0) h0hi]
  · nlinarith [mul_nonneg h0hi (sub_nonneg.2 hy0.2)]
  · have := hf.le_slope_of_hasDerivAt hy hy0 h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    nlinarith [mul_le_mul_of_nonneg_right hlo (sub_nonneg.2 h.le),
      mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 y0) (neg_nonneg.2 h0lo)]

open Filter in
/-- **`log x ≤ 8·x^(1/8)`** for `x > 0`. An explicit (non-asymptotic)
bound, from `log t ≤ t - 1` applied to `t := x^(1/8)` via `log(x^(1/8))
= (1/8)·log x`. -/
theorem log_le_eight_mul_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 8)) ≤ x ^ ((1 : ℝ) / 8) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- `logb 2 (a / b) ≤ m / n` from the integer inequality `a ^ n ≤ b ^ n * 2 ^ m`. -/
theorem logb_div_le_of_pow_le {a b m n : ℕ} (h : a ^ n ≤ b ^ n * 2 ^ m)
    (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num) (hn : 0 < n := by norm_num) :
    Real.logb 2 ((a : ℝ) / b) ≤ m / n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity) (by exact_mod_cast h : (a : ℝ) ^ n ≤ b ^ n * 2 ^ m)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  rw [Real.logb, Real.log_div ha'.ne' hb'.ne', div_le_div_iff₀ (Real.log_pos one_lt_two) hn']
  linarith

/-- `m / n ≤ logb 2 (a / b)` from the integer inequality `b ^ n * 2 ^ m ≤ a ^ n`. -/
theorem le_logb_div_of_pow_le {a b m n : ℕ} (h : b ^ n * 2 ^ m ≤ a ^ n)
    (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num) (hn : 0 < n := by norm_num) :
    (m : ℝ) / n ≤ Real.logb 2 ((a : ℝ) / b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity) (by exact_mod_cast h : (b : ℝ) ^ n * 2 ^ m ≤ a ^ n)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  rw [Real.logb, Real.log_div ha'.ne' hb'.ne', div_le_div_iff₀ hn' (Real.log_pos one_lt_two)]
  linarith

/-- `-(m / n) ≤ logb 2 (a / b)` from the integer inequality `b ^ n ≤ a ^ n * 2 ^ m`. -/
theorem neg_le_logb_div_of_pow_le {a b m n : ℕ} (h : b ^ n ≤ a ^ n * 2 ^ m)
    (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num) (hn : 0 < n := by norm_num) :
    -((m : ℝ) / n) ≤ Real.logb 2 ((a : ℝ) / b) := by
  have := logb_div_le_of_pow_le h hb ha hn
  rw [← inv_div (a : ℝ) b, Real.logb_inv] at this
  linarith

/-- `logb 2 (a / b) ≤ -(m / n)` from the integer inequality `a ^ n * 2 ^ m ≤ b ^ n`. -/
theorem logb_div_le_neg_of_pow_le {a b m n : ℕ} (h : a ^ n * 2 ^ m ≤ b ^ n)
    (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num) (hn : 0 < n := by norm_num) :
    Real.logb 2 ((a : ℝ) / b) ≤ -((m : ℝ) / n) := by
  have := le_logb_div_of_pow_le h hb ha hn
  rw [← inv_div (a : ℝ) b, Real.logb_inv] at this
  linarith

open Filter Finset Real Topology in
/-- `exp x ≤ 2` for `x ≤ 1/2`. -/
theorem exp_le_two {x : ℝ} (h1 : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos x
  have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

open Filter Finset Real Topology in
/-- For `δ > 0`, eventually `c ≤ k ^ δ`. -/
theorem eventually_ge_rpow {c δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, c ≤ (k : ℝ) ^ δ :=
  (tendsto_nat_rpow_atTop hδ).eventually_ge_atTop c

/-- `Real.binEntropy` in its defining form. Mathlib does not expose the definition's body to
other modules, so it is recovered from `Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`. -/
theorem binEntropy_eq_mul_log_inv (p : ℝ) :
    Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  simp only [Real.log_inv]
  ring

open Finset Real in
/-- **The entropy–binomial bound.** For `b ≤ a`,
`log (a.choose b) ≤ a * binEntropy (b / a)`. -/
theorem log_choose_le_mul_binEntropy {a b : ℕ} (hb : b ≤ a) :
    Real.log (a.choose b) ≤ a * Real.binEntropy (b / a : ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases eq_or_ne b a with hba | hba
  · rw [hba, Nat.choose_self]
    have hbne : ((a : ℝ)) ≠ 0 := by
      rw [hba] at hb0; exact_mod_cast hb0
    simp [div_self hbne]
  -- now `0 < b < a`, so `p := b / a ∈ (0, 1)`
  have ha : (0 : ℝ) < a := by exact_mod_cast hb0.bot_lt.trans_le hb
  set p : ℝ := (b : ℝ) / a with hp_def
  have hp0 : 0 < p := by positivity [Nat.pos_of_ne_zero hb0]
  have hp1 : p < 1 := by
    rw [hp_def, div_lt_one ha]
    exact_mod_cast lt_of_le_of_ne hb hba
  have hpos : 0 < p ^ b * (1 - p) ^ (a - b) * (a.choose b : ℝ) := by
    have : (0 : ℝ) < a.choose b := by exact_mod_cast Nat.choose_pos hb
    have : 0 < 1 - p := by linarith
    positivity
  -- the `b`-th term of the binomial expansion of `1 = (p + (1 - p)) ^ a` is at most `1`
  have hle : p ^ b * (1 - p) ^ (a - b) * (a.choose b : ℝ) ≤ 1 := by
    have h := add_pow p (1 - p) a
    simp only [add_sub_cancel, one_pow] at h
    refine le_of_le_of_eq (Finset.single_le_sum
      (f := fun m => p ^ m * (1 - p) ^ (a - m) * (a.choose m : ℝ)) ?_
      (Finset.mem_range_succ_iff.2 hb)) h.symm
    intro m _
    have : 0 < 1 - p := by linarith
    positivity
  have key := (Real.log_nonpos_iff hpos.le).2 hle
  rw [Real.log_mul (by positivity) (by exact_mod_cast Nat.choose_ne_zero hb),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub hb] at key
  have h1 : (a : ℝ) * p = b := by rw [hp_def]; field_simp
  rw [binEntropy_eq_mul_log_inv, Real.log_inv, Real.log_inv]
  have h2 : (a : ℝ) * (1 - p) = a - b := by rw [mul_sub, h1, mul_one]
  nlinarith [congrArg (· * Real.log p) h1, congrArg (· * Real.log (1 - p)) h2]

end CGMS
