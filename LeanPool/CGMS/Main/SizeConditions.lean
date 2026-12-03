/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.FromDiagonal
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# Eventual size conditions and the entropy function for Theorem 1.1

Theorem 1.1 (`CGMS.ramseyNumber_diag_le_of_sizeConditions`) is stated for a given `k` satisfying a
long list of explicit
numerical side conditions (the `Big...` predicates of the earlier files, and a number of
real-analytic inequalities in `eps k = k ^ (-1/4)`). This file shows that every such
condition holds eventually, at the parameter `μ = 2/5` used in the final argument, and packages the
results as thresholds `N` beyond which all of them hold simultaneously. The only hypotheses of
`ramseyNumber_diag_le_of_sizeConditions` not covered here are `hok111_le` and `hxsmall`.

The file also contains the first part of the Isabelle theory `The_Proof.thy`: the binary entropy
function `binEntropyTwo` in base `2` and its basic properties, the bound `log₂ (a choose b) ≤ a *
binEntropyTwo (b / a)`
(`logb_choose_le_mul_binEntropy`), the auxiliary functions `gg`, `f1`, `f2`, `ff`, `ffGG`, and the
two consequences
`from_11_1_DD` and `from_11_1_le_bigG` of Lemmas 11.2 and 11.3 used in the proof of Lemma 11.1.

This file translates part of the Isabelle theory `The_Proof.thy` (lines 10–558) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.log_choose_le_mul_binEntropy`: `log (a.choose b) ≤ a * binEntropy (b / a)`.
* `CGMS.eventually_main11_explicit`: the explicit `k`-only conditions of
  `ramseyNumber_diag_le_of_sizeConditions` hold for all
  large `k`.
* `CGMS.eventually_main11_composite`: the composite thresholds (`BigX71`, `BigRed53`, `BigBlue41`,
  `BigZZ81`, ...) hold at `μ = 2/5` for all large `l`.
* `CGMS.eventually_main11_all_but_two`: all hypotheses of `ramseyNumber_diag_le_of_sizeConditions`
  except `hok111_le` and
  `hxsmall` hold for all large `k`.
* `CGMS.binEntropyTwo`: the binary entropy function in base `2`.
* `CGMS.logb_choose_le_mul_binEntropy`: the bound `log₂ (a choose b) ≤ a * binEntropyTwo (b / a)`.
* `CGMS.ffGG`: the bounding function `max 1.9 (min (ff x y) (bigG μ x y))`.
* `CGMS.Book.from_11_1_DD`, `CGMS.Book.from_11_1_le_bigG`: the bounds on `log₂ (n + 1) / k` in terms
  of `FF` and `GG`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The entropy–binomial bound

This section proves `Real.log (a.choose b) ≤ a * Real.binEntropy (b / a)` for `b ≤ a`.
-/

section BinaryEntropy

namespace CGMS


open Real Finset


end CGMS

end BinaryEntropy


section Main11ExplicitEventually

/-!
### Eventual validity of the explicit `k`-only hypotheses of
`ramseyNumber_diag_le_of_sizeConditions`

This section proves `∀ᶠ k in atTop` for the *explicit* real-analytic clauses only (`big1`, `big2`,
`big13`, `hεk`, `hbigμ`, `hbig_le1`, `hpowrle`, `hok10_1_le`, `Inequality85`, `Inequality86`,
`Big39`, `Big42a`, `Big42b`, `BigY65Bblue`, `16 ≤ k`). It does not cover `BigX71`, `BigX75`,
`BigRed53`, `BigBlue41`, `BigZZ81`, `BigHeightUpperBound`, `hp0Min613`, `hp0min12`, `hok111_le`,
`hxsmall`, or the existence of a `BookBasis`; those are treated in the next section or elsewhere.
-/

open Filter Topology
namespace CGMS



/-- `tt k = k ^ (-1/16)`, so that `eps k = tt k ^ 4`, `eps k ^ (1/2) = tt k ^ 2` and
`1 / k = tt k ^ 16`. -/
@[expose] noncomputable def tt (k : ℕ) : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 16)

/-- `tt k` tends to `0`. -/
theorem tendsto_tt : Tendsto tt atTop (𝓝 0) := by
  have := tendsto_nat_rpow_neg (a := (1 : ℝ) / 16) (by norm_num)
  refine this.congr (fun k => ?_)
  simp [tt]; ring_nf

/-- `tt k` is positive for `k > 0`. -/
private theorem tt_pos {k : ℕ} (hk : 0 < k) : 0 < tt k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

/-- `eps k = tt k ^ 4`. -/
private theorem eps_eq_tt {k : ℕ} (hk : 0 < k) : eps k = tt k ^ 4 := by
  have hx : (0 : ℝ) ≤ k := by positivity
  unfold eps tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `eps k ^ (1/2) = tt k ^ 2`. -/
theorem eps_half_eq {k : ℕ} (hk : 0 < k) : eps k ^ ((1 : ℝ) / 2) = tt k ^ 2 := by
  have ht := (tt_pos hk).le
  rw [eps_eq_tt hk, ← Real.rpow_natCast_mul ht 4 _, ← Real.rpow_natCast]; norm_num

/-- `eps k ^ (-1/2) = (tt k ^ 2)⁻¹`. -/
private theorem eps_neg_half_eq {k : ℕ} (hk : 0 < k) : eps k ^ ((-1 : ℝ) / 2) = (tt k ^ 2)⁻¹ := by
  have ht := (tt_pos hk).le
  have : eps k ^ ((-1 : ℝ) / 2) = (eps k ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by rw [eps_eq_tt hk]; positivity)]; congr 1; ring
  rw [this, eps_half_eq hk]

/-- `eps k ^ (1/4) = tt k`. -/
theorem eps_quarter_eq {k : ℕ} (hk : 0 < k) : eps k ^ ((1 : ℝ) / 4) = tt k := by
  have ht := (tt_pos hk).le
  rw [eps_eq_tt hk, ← Real.rpow_natCast_mul ht 4 _]; norm_num

/-- `1 / k = tt k ^ 16`. -/
private theorem inv_nat_eq_tt {k : ℕ} (hk : 0 < k) : 1 / (k : ℝ) = tt k ^ 16 := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [Real.rpow_neg_one]

/-- For every `c > 0`, eventually `0 < tt k` and `tt k ≤ c`. -/
private theorem eventually_tt_le {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℕ in atTop, 0 < tt k ∧ tt k ≤ c := by
  filter_upwards [tendsto_tt.eventually (Iic_mem_nhds hc), eventually_gt_atTop 0] with k h1 h2
  exact ⟨tt_pos h2, h1⟩


/-- Companion of `one_add_rpow_le_exp`: `exp (-(e * y)) ≤ (1 + e) ^ (-y)`. -/
private theorem exp_le_exp_neg_one_add_rpow {e y : ℝ} (he : 0 ≤ e) (hy : 0 ≤ y) :
    Real.exp (-(e * y)) ≤ (1 + e) ^ (-y) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + e by linarith)
  nlinarith



/-- `k ^ (-1/16) = tt k`. -/
private theorem kneg16 (k : ℕ) : (k : ℝ) ^ ((-1 : ℝ) / 16) = tt k := by
  unfold tt; congr 1

/-- Eventually `(1 + eps k) ^ 2 * eps k ^ (1/2) ≤ 1`. -/
private theorem eventually_big1 : ∀ᶠ k : ℕ in atTop, (1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1 :=
    by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [eps_half_eq hk, eps_eq_tt hk]
  have a : tt k ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have b : tt k ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ h0.le h1 4).trans (by norm_num)
  have c : (1 + tt k ^ 4) ^ 2 ≤ (17 / 16)^2 := by
    have : 0 ≤ tt k ^ 4 := by positivity
    nlinarith
  have d : 0 ≤ tt k ^ 2 := by positivity
  nlinarith

/-- Eventually `eps k ^ (1/2) ≤ 1/3`. -/
private theorem eventually_big13 : ∀ᶠ k : ℕ in atTop, eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3 := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [eps_half_eq hk]; nlinarith

/-- Eventually `1 / k < 1/2 - 3 * eps k`. -/
private theorem eventually_hεk : ∀ᶠ k : ℕ in atTop, 1 / (k : ℝ) < 1 / 2 - 3 * eps k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [inv_nat_eq_tt hk, eps_eq_tt hk]
  have b : tt k ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ h0.le h1 4).trans (by norm_num)
  have c : tt k ^ 16 ≤ tt k ^ 4 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
  linarith

/-- Eventually `(1 + eps k) ^ (2 * eps k ^ (-1/2)) ≤ 2`. -/
private theorem eventually_big2 : ∀ᶠ k : ℕ in atTop,
    (1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2 := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [eps_neg_half_eq hk, eps_eq_tt hk]
  have hy : 0 ≤ 2 * (tt k ^ 2)⁻¹ := by positivity
  refine (one_add_rpow_le_exp (by positivity) hy).trans ?_
  have : tt k ^ 4 * (2 * (tt k ^ 2)⁻¹) = 2 * tt k ^ 2 := by
    field_simp
  rw [this]
  apply exp_le_two; nlinarith

/-- `Big39 k` holds for all large `k`. -/
private theorem eventually_big39 : ∀ᶠ k : ℕ in atTop, Big39 k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  unfold Big39
  rw [eps_neg_half_eq hk, eps_eq_tt hk]
  have hy : 0 ≤ 2 * (tt k ^ 2)⁻¹ := by positivity
  have h := exp_le_exp_neg_one_add_rpow (e := tt k ^ 4) (by positivity) hy
  have e1 : tt k ^ 4 * (2 * (tt k ^ 2)⁻¹) = 2 * tt k ^ 2 := by field_simp
  rw [e1] at h
  have e2 : (-2 : ℝ) * (tt k ^ 2)⁻¹ = -(2 * (tt k ^ 2)⁻¹) := by ring
  rw [e2]
  refine le_trans ?_ h
  have h2 := exp_le_two (x := 2 * tt k ^ 2) (by nlinarith)
  rw [Real.exp_neg]
  rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (Real.exp_pos _) h2

/-- `Big42a k` holds for all large `k`. -/
private theorem eventually_big42a : ∀ᶠ k : ℕ in atTop, Big42a k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 10 by norm_num), eventually_gt_atTop 0] with
      k
      ⟨h0, h1⟩ hk
  unfold Big42a
  rw [eps_half_eq hk, eps_eq_tt hk, kneg16]
  have hpos : 0 < 1 - tt k ^ 2 := by nlinarith
  rw [div_le_iff₀ hpos]
  have a : tt k ^ 2 ≤ tt k * (1 / 10) := by nlinarith
  have t3 : tt k ^ 3 ≤ tt k * (1 / 100) := by nlinarith [pow_nonneg h0.le 2]
  have t4 : tt k ^ 4 ≤ tt k * (1 / 1000) := by nlinarith [pow_nonneg h0.le 3]
  have t8 : tt k ^ 8 ≤ tt k ^ 4 * (1 / 10000) := by
    have : tt k ^ 4 ≤ 1 / 10000 := by nlinarith [pow_nonneg h0.le 3]
    nlinarith [pow_nonneg h0.le 4]
  nlinarith [pow_nonneg h0.le 4]



/-- Eventually `(1 + eps k) ^ (-⌊2 * eps k ^ (-1/2)⌋₊) ≤ 1 - eps k ^ (1/2)`. -/
private theorem eventually_Y65 : ∀ᶠ k : ℕ in atTop,
    (1 + eps k) ^ (-(⌊2 * eps k ^ ((-1 : ℝ) / 2)⌋₊ : ℝ)) ≤ 1 - eps k ^ ((1 : ℝ) / 2) := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [eps_neg_half_eq hk, eps_half_eq hk, eps_eq_tt hk]
  set t := tt k with ht
  set n : ℕ := ⌊2 * (t ^ 2)⁻¹⌋₊ with hn
  have hlt : 2 * (t ^ 2)⁻¹ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht2 : 0 < t ^ 2 := by positivity
  have hnt : 2 * t ^ 2 - t ^ 4 ≤ (n : ℝ) * t ^ 4 := by
    have : 2 * (t ^ 2)⁻¹ * t ^ 4 = 2 * t ^ 2 := by field_simp
    nlinarith [pow_pos h0 4]
  have hL := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t ^ 4 by positivity)
  have hL2 : t ^ 4 ≤ Real.log (1 + t ^ 4) * (1 + t ^ 4) := by
    have : 1 - (1 + t ^ 4)⁻¹ = t ^ 4 / (1 + t ^ 4) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hL; exact hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hA : 3 / 2 * t ^ 2 ≤ (n : ℝ) * Real.log (1 + t ^ 4) := by
    have h1 : (n : ℝ) * t ^ 4 ≤ (n : ℝ) * Real.log (1 + t ^ 4) * (1 + t ^ 4) := by nlinarith
    have h2 : 3 / 2 * t ^ 2 * (1 + t ^ 4) ≤ (n : ℝ) * t ^ 4 := by
      have a : t ^ 2 ≤ 1 / 16 := by nlinarith
      have b : t ^ 4 ≤ 1 / 256 := by nlinarith [pow_nonneg h0.le 2]
      have c : t ^ 6 ≤ t ^ 2 * (1 / 256) := by nlinarith [pow_nonneg h0.le 2, pow_nonneg h0.le 4]
      nlinarith
    exact le_of_mul_le_mul_right (h2.trans h1) (by positivity)
  rw [Real.rpow_def_of_pos (by positivity)]
  have hx : t ^ 2 ≤ 1 / 3 := by nlinarith
  have e1 : Real.exp (-(n * Real.log (1 + t ^ 4))) ≤ Real.exp (-(3 / 2 * t ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e2 : 1 + 3 / 2 * t ^ 2 ≤ Real.exp (3 / 2 * t ^ 2) := by
    linarith [Real.add_one_le_exp (3 / 2 * t ^ 2)]
  have e3 : Real.exp (-(3 / 2 * t ^ 2)) * Real.exp (3 / 2 * t ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have e4 := Real.exp_pos (3 / 2 * t ^ 2)
  have e5 := Real.exp_pos (-(3 / 2 * t ^ 2))
  have : Real.log (1 + t ^ 4) * -(n : ℝ) = -(n * Real.log (1 + t ^ 4)) := by ring
  rw [this]
  refine e1.trans ?_
  nlinarith

/-- `BigY65Bblue l` holds for some `l`. -/
private theorem exists_BigY65Bblue : ∃ l, BigY65Bblue l := by
  obtain ⟨l, hl⟩ := eventually_atTop.mp eventually_Y65
  exact ⟨l, hl⟩

/-- Eventually `1 ≤ (2/5) ^ 2 * k`. -/
private theorem eventually_hbigμ : ∀ᶠ k : ℕ in atTop, 1 ≤ (2 / 5 : ℝ) ^ 2 * (k : ℝ) := by
  filter_upwards [eventually_ge_atTop 7] with k hk
  have : (7 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- Eventually `3 / (k * log 2) ≤ 1 / 2 ^ 19`. -/
private theorem eventually_hok10_1 : ∀ᶠ k : ℕ in atTop, 3 / ((k : ℝ) * Real.log 2) ≤ (1 / 2 ^ 19 :
    ℝ) := by
  filter_upwards [eventually_ge_atTop (3 * 2 ^ 20)] with k hk
  have hk' : (3 * 2 ^ 20 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkp : (0 : ℝ) < k := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Eventually `2 / (1 - 2/5) * k ^ (-1/40) < 1`. -/
private theorem eventually_hbig_le1 : ∀ᶠ k : ℕ in atTop,
    (2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1 := by
  filter_upwards [eventually_ge_rpow (c := 4) (δ := (1 : ℝ) / 40) (by norm_num), eventually_gt_atTop
      0]
      with k h hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have : (k : ℝ) ^ ((-1 : ℝ) / 40) = ((k : ℝ) ^ ((1 : ℝ) / 40))⁻¹ := by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  rw [this]
  have hp : 0 < (k : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_pos_of_pos hx _
  rw [show (2 / (1 - (2 / 5 : ℝ))) = 10 / 3 by norm_num, ← div_eq_mul_inv, div_lt_one hp]
  linarith

/-- Eventually `2 / (1 - 2/5) * k ^ (-1/20) ≤ 1 / 2 ^ 19`. -/
private theorem eventually_hpowrle : ∀ᶠ k : ℕ in atTop,
    (2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ (1 / 2 ^ 19 : ℝ) := by
  filter_upwards [eventually_ge_rpow (c := 2 ^ 21) (δ := (1 : ℝ) / 20) (by norm_num),
      eventually_gt_atTop 0] with k h hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have : (k : ℝ) ^ ((-1 : ℝ) / 20) = ((k : ℝ) ^ ((1 : ℝ) / 20))⁻¹ := by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  rw [this]
  have hp : 0 < (k : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hx _
  rw [show (2 / (1 - (2 / 5 : ℝ))) = 10 / 3 by norm_num, ← div_eq_mul_inv, div_le_iff₀ hp]
  nlinarith

/-- `Inequality86 (2/5) k` holds for all large `k`. -/
private theorem eventually_ineq86 : ∀ᶠ k : ℕ in atTop, Inequality86 (2 / 5) k := by
  filter_upwards [eventually_ge_rpow (c := 4) (δ := (1 : ℝ) / 40) (by norm_num), eventually_gt_atTop
      0]
      with k h hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Inequality86
  have e : (k : ℝ) ^ ((39 : ℝ) / 40) = (k : ℝ) ^ ((19 : ℝ) / 20) * (k : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_add hx]; congr 1; norm_num
  rw [e, show (2 / (1 - (2 / 5 : ℝ))) = 10 / 3 by norm_num]
  have hp : 0 < (k : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hx _
  nlinarith

/-- `Inequality85 k` holds for all large `k`. -/
private theorem eventually_ineq85 : ∀ᶠ k : ℕ in atTop, Inequality85 k := by
  filter_upwards [eventually_ge_rpow (c := 3) (δ := (1 : ℝ) / 80) (by norm_num), eventually_gt_atTop
      0]
      with k h hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Inequality85
  rw [eps_quarter_eq hk]
  have e1 : tt k * (k : ℝ) = (k : ℝ) ^ ((15 : ℝ) / 16) := by
    unfold tt
    have h := (Real.rpow_add hx (-(1 : ℝ) / 16) 1).symm
    rw [Real.rpow_one] at h
    rw [h]; congr 1; norm_num
  have e2 : (k : ℝ) ^ ((19 : ℝ) / 20) = (k : ℝ) ^ ((15 : ℝ) / 16) * (k : ℝ) ^ ((1 : ℝ) / 80) := by
    rw [← Real.rpow_add hx]; congr 1; norm_num
  have hp : 0 < (k : ℝ) ^ ((15 : ℝ) / 16) := Real.rpow_pos_of_pos hx _
  rw [e2, mul_assoc, e1]
  nlinarith


/-- `Big42b k` holds for all large `k`. -/
private theorem eventually_big42b : ∀ᶠ k : ℕ in atTop, Big42b k := by
  filter_upwards [eventually_ge_rpow (c := 40) (δ := (1 : ℝ) / 80) (by norm_num),
    eventually_tt_le (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 0] with k h ⟨h0, h1⟩ hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Big42b
  rw [eps_half_eq hk, kneg16]
  set K := (k : ℝ) ^ ((15 : ℝ) / 16) with hK
  have e1 : tt k * (k : ℝ) = K := by
    unfold tt
    have h := (Real.rpow_add hx (-(1 : ℝ) / 16) 1).symm
    rw [Real.rpow_one] at h
    rw [h]; congr 1; norm_num
  have e2 : (k : ℝ) ^ ((19 : ℝ) / 20) = K * (k : ℝ) ^ ((1 : ℝ) / 80) := by
    rw [hK, ← Real.rpow_add hx]; congr 1; norm_num
  have hKpos : 0 < K := Real.rpow_pos_of_pos hx _
  have hK1 : 1 ≤ K := Real.one_le_rpow hx1 (by norm_num)
  have hk78 : (k : ℝ) ^ ((7 : ℝ) / 8) ≤ K := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hinv : (eps k)⁻¹ = (k : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold eps
    rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hx.le, inv_inv]
  have hlog : Real.log k ≤ 8 * (k : ℝ) ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 8 by norm_num)
    linarith [show (k : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * (k : ℝ) ^ ((1 : ℝ) / 8) by ring]
  have hk38 : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ K := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hk18 : 0 < (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hx1
  have hq : 2 * Real.log k / eps k ≤ 16 * K := by
    rw [div_eq_mul_inv, hinv]
    nlinarith [mul_le_mul_of_nonneg_right hlog hk18.le]
  have hnum0 : 0 ≤ 1 + 2 * Real.log k / eps k + 2 * (k : ℝ) ^ ((7 : ℝ) / 8) := by
    have : 0 ≤ 2 * Real.log k / eps k := by
      rw [div_eq_mul_inv, hinv]; positivity
    have : 0 ≤ (k : ℝ) ^ ((7 : ℝ) / 8) := by positivity
    linarith
  have hnum : 1 + 2 * Real.log k / eps k + 2 * (k : ℝ) ^ ((7 : ℝ) / 8) ≤ 19 * K := by linarith
  have hD : 1 / 2 ≤ 1 - tt k ^ 2 := by nlinarith
  have hdiv : (1 + 2 * Real.log k / eps k + 2 * (k : ℝ) ^ ((7 : ℝ) / 8)) / (1 - tt k ^ 2) ≤ 38 * K
      :=
      by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [e2]
  have : 2 * tt k * (k : ℝ) = 2 * K := by rw [mul_assoc, e1]
  rw [this]
  nlinarith


/-- Joint eventual validity of every explicit k-only clause of
`ramseyNumber_diag_le_of_sizeConditions`. -/
private theorem eventually_main11_explicit : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    (16 ≤ k) ∧ BigY65Bblue k ∧
    ((1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1) ∧
    ((1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2) ∧
    (eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3) ∧
    (1 / (k : ℝ) < 1 / 2 - 3 * eps k) ∧
    (1 ≤ (2 / 5 : ℝ) ^ 2 * (k : ℝ)) ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1) ∧
    Inequality85 k ∧ Big39 k ∧ Big42a k ∧ Big42b k ∧ Inequality86 (2 / 5) k ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ (1 / 2 ^ 19 : ℝ)) ∧
    (3 / ((k : ℝ) * Real.log 2) ≤ (1 / 2 ^ 19 : ℝ)) := by
  obtain ⟨l, hl⟩ := exists_BigY65Bblue
  have h : ∀ᶠ k : ℕ in atTop, (16 ≤ k) ∧ (l ≤ k) ∧
    ((1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1) ∧
    ((1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2) ∧
    (eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3) ∧
    (1 / (k : ℝ) < 1 / 2 - 3 * eps k) ∧
    (1 ≤ (2 / 5 : ℝ) ^ 2 * (k : ℝ)) ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1) ∧
    Inequality85 k ∧ Big39 k ∧ Big42a k ∧ Big42b k ∧ Inequality86 (2 / 5) k ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ (1 / 2 ^ 19 : ℝ)) ∧
    (3 / ((k : ℝ) * Real.log 2) ≤ (1 / 2 ^ 19 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop l, eventually_big1,
      eventually_big2, eventually_big13, eventually_hεk, eventually_hbigμ,
      eventually_hbig_le1, eventually_ineq85, eventually_big39, eventually_big42a,
      eventually_big42b, eventually_ineq86, eventually_hpowrle, eventually_hok10_1]
      with k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨max N l, fun k hk => ?_⟩
  obtain ⟨a1, a2, r⟩ := hN k (le_trans (le_max_left _ _) hk)
  exact ⟨a1, fun m hm => hl m (le_trans (le_trans (le_max_right _ _) hk) hm), r⟩

end CGMS

end Main11ExplicitEventually


section Main11CompositeEventually

/-!
### Eventual validity of the composite thresholds of `ramseyNumber_diag_le_of_sizeConditions`

This section shows that the composite size thresholds of `ramseyNumber_diag_le_of_sizeConditions`
hold at `μ = 2/5`
(`BigX71`, `BigX75`, `BigZZ81`, `BigRed53`, `BigRed51` and the `k`-only facts they unfold to), and
provides a `BookBasis` with `p0Min = 1/2`. It does not cover `hok111_le` or `hxsmall`
(`BigCloser101`, uniformly in `l`).
-/


open Filter Topology
namespace CGMS


/-- `eps k ^ (-1/4) = (tt k)⁻¹`. -/
private theorem eps_neg_quarter_eq {k : ℕ} (hk : 0 < k) : eps k ^ ((-1 : ℝ) / 4) = (tt k)⁻¹ := by
  have ht := tt_pos hk
  have : eps k ^ ((-1 : ℝ) / 4) = (eps k ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg (by rw [eps_eq_tt hk]; positivity)]; congr 1; ring
  rw [this, eps_quarter_eq hk]

/-- `BigHeightUpperBound k` holds for all large `k`. -/
private theorem eventually_hub : ∀ᶠ k : ℕ in atTop, BigHeightUpperBound k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 8 by norm_num), eventually_ge_atTop 4,
    eventually_ge_rpow (c := 1) (δ := (1 : ℝ) / 2) (by norm_num)] with k ⟨h0, h1⟩ hk3 _
  have hx : (0 : ℝ) < k := by positivity
  have hk3' : (4 : ℝ) ≤ k := by exact_mod_cast hk3
  unfold BigHeightUpperBound qfunBase hgtMaximum
  rw [eps_eq_tt (by omega)]
  set t := tt k
  set L := Real.log k with hL
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    rw [hL, Real.le_log_iff_exp_le hx]; linarith
  set h := ⌊2 * L / t ^ 4⌋₊ with hh
  have hlt : 2 * L / t ^ 4 < h + 1 := Nat.lt_floor_add_one _
  have ht4 : 0 < t ^ 4 := by positivity
  have hh1 : 2 * L - t ^ 4 ≤ h * t ^ 4 := by
    have := (div_lt_iff₀ ht4).mp hlt; nlinarith
  have hlog : t ^ 4 ≤ Real.log (1 + t ^ 4) * (1 + t ^ 4) := by
    have hL' := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t ^ 4 by positivity)
    have : 1 - (1 + t ^ 4)⁻¹ = t ^ 4 / (1 + t ^ 4) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hL'; exact hL'
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have key : 3 / 2 * L ≤ h * Real.log (1 + t ^ 4) := by
    have a : (h:ℝ) * t ^ 4 ≤ h * Real.log (1 + t ^ 4) * (1 + t ^ 4) := by nlinarith
    have t8 : t ^ 4 ≤ 1 / 4096 := by
      have : t ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith [pow_nonneg h0.le 2]
    have b : 3 / 2 * L * (1 + t ^ 4) ≤ h * t ^ 4 := by nlinarith
    exact le_of_mul_le_mul_right (b.trans a) (by positivity)
  have hpow : (1 + t ^ 4) ^ h = Real.exp (h * Real.log (1 + t ^ 4)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have : (k:ℝ) ^ (3 / 2:ℝ) ≤ Real.exp (h * Real.log (1 + t ^ 4)) := by
    rw [Real.rpow_def_of_pos hx]; apply Real.exp_le_exp.mpr; nlinarith
  have hk32 : (k:ℝ) + 1 < (k:ℝ) ^ (3 / 2:ℝ) := by
    have : (k:ℝ) ^ (3 / 2:ℝ) = k * (k:ℝ) ^ (1 / 2:ℝ) := by
      rw [show (3 / 2:ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
    have hs : (2 : ℝ) ≤ (k:ℝ) ^ (1 / 2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]; apply Real.le_sqrt_of_sq_le; nlinarith
    nlinarith
  rw [hpow]
  rw [lt_div_iff₀ hx]
  linarith

/-- Eventually `okFun26 k - okFun28 k ≤ k`. -/
private theorem eventually_ok2628 : ∀ᶠ k : ℕ in atTop, okFun26 k - okFun28 k ≤ k := by
  filter_upwards [eventually_ge_rpow (c := 40) (δ := (1 : ℝ) / 8) (by norm_num), eventually_gt_atTop
      0]
    with k h hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold okFun26 okFun28
  have hinv : (eps k)⁻¹ = (k : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold eps
    rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hx.le, inv_inv]
  have hlog : Real.log k ≤ 8 * (k : ℝ) ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 8 by norm_num)
    linarith [show (k : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * (k : ℝ) ^ ((1 : ℝ) / 8) by ring]
  have h78 : (k : ℝ) ^ ((7 : ℝ) / 8) = (k : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
    rw [← Real.rpow_neg hx.le, ← Real.rpow_one_add' hx.le (by norm_num)]; congr 1; norm_num
  have hk38 : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hk4 : 0 < (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have hq : 2 * Real.log k / eps k ≤ 16 * (k : ℝ) ^ ((7 : ℝ) / 8) := by
    rw [div_eq_mul_inv, hinv]
    nlinarith [mul_le_mul_of_nonneg_right hlog hk4.le]
  have hp : 0 < (k : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hx _
  have : 18 * (k : ℝ) ^ ((7 : ℝ) / 8) ≤ k := by
    rw [h78]
    have : 18 ≤ (k : ℝ) ^ ((1 : ℝ) / 8) := by linarith
    rw [mul_comm 18, mul_assoc]
    have : 18 * ((k : ℝ) ^ ((1 : ℝ) / 8))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; linarith
    nlinarith
  linarith

/-- `BigZZ82 k` holds for all large `k`. -/
private theorem eventually_zz82 : ∀ᶠ k : ℕ in atTop, BigZZ82 k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  unfold BigZZ82
  rw [eps_half_eq hk, eps_neg_quarter_eq hk, eps_eq_tt hk]
  have hy : 0 ≤ (tt k)⁻¹ := by positivity
  have h := one_add_rpow_le_exp (e := tt k ^ 4) (by positivity) hy
  have e1 : tt k ^ 4 * (tt k)⁻¹ = tt k ^ 3 := by field_simp
  rw [e1] at h
  have hx3 : tt k ^ 3 ≤ 1 := by
    have : tt k ^ 3 ≤ 1 := pow_le_one₀ h0.le (by linarith)
    exact this
  have := exp_le_one_add_add_sq (x := tt k ^ 3) (by positivity) hx3
  have a : tt k ^ 3 ≤ tt k ^ 2 * (1 / 4) := by nlinarith [sq_nonneg (tt k)]
  have b : (tt k ^ 3) ^ 2 ≤ tt k ^ 2 * (1 / 16) := by
    have : (tt k ^ 3) ^ 2 = tt k ^ 6 := by ring
    rw [this]
    have t4 : tt k ^ 4 ≤ 1 / 16 := by
      have : tt k ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (tt k)]
    nlinarith [mul_le_mul_of_nonneg_left t4 (sq_nonneg (tt k))]
  change (1 + tt k ^ 4) ^ (tt k)⁻¹ ≤ 1 + tt k ^ 2
  nlinarith [sq_nonneg (tt k)]

/-- Eventually `2 ≤ k` and `2 / k ^ 2 ≤ eps k ^ (1/2) / k`, the core of `BigX78 k`. -/
private theorem eventually_x78_core : ∀ᶠ k : ℕ in atTop,
    2 ≤ k ∧ 2 / (k : ℝ) ^ 2 ≤ eps k ^ ((1 : ℝ) / 2) / k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 2] with k
      ⟨h0, h1⟩ hk
  refine ⟨hk, ?_⟩
  have hk0 : 0 < k := by omega
  have hx : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [eps_half_eq hk0, div_le_div_iff₀ (by positivity) hx]
  have hinv := inv_nat_eq_tt hk0
  have : 2 * (k:ℝ) ≤ tt k ^ 2 * (k:ℝ) ^ 2 := by
    have e : tt k ^ 16 * k = 1 := by rw [← hinv]; field_simp
    have h14 : tt k ^ 14 ≤ (1 / 2:ℝ) ^ 14 := pow_le_pow_left₀ h0.le h1 14
    have h14' : 4 * tt k ^ 14 ≤ 1 := by norm_num at h14 ⊢; linarith
    have e2 : tt k ^ 2 * k * tt k ^ 14 = 1 := by rw [← e]; ring
    have h14p : 0 < tt k ^ 14 := by positivity
    have : 2 ≤ tt k ^ 2 * k := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith
  linarith

/-- `BigX79 k` holds for all large `k`. -/
private theorem eventually_x79 : ∀ᶠ k : ℕ in atTop, BigX79 k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 8 by norm_num), eventually_x78_core,
    eventually_gt_atTop 0] with k ⟨h0, h1⟩ ⟨a, b⟩ hk
  refine ⟨?_, a, b⟩
  rw [eps_neg_quarter_eq hk, eps_eq_tt hk]
  set t := tt k
  have hy : 0 ≤ t⁻¹ + 1 := by positivity
  have h := one_add_rpow_le_exp (e := t ^ 4) (by positivity) hy
  have e1 : t ^ 4 * (t⁻¹ + 1) = t ^ 3 + t ^ 4 := by field_simp
  rw [e1] at h
  have t2 : t ^ 2 ≤ 1 / 64 := by nlinarith
  have t3 : t ^ 3 ≤ 1 / 512 := by nlinarith [sq_nonneg t]
  have t4 : t ^ 4 ≤ 1 / 4096 := by nlinarith [sq_nonneg t]
  have hx : t ^ 3 + t ^ 4 ≤ 1 := by linarith
  have h2 := exp_le_one_add_add_sq (x := t ^ 3 + t ^ 4) (by positivity) hx
  rw [div_le_iff₀ (by positivity)]
  have hq : (t ^ 3 + t ^ 4) ^ 2 ≤ t ^ 4 * (t⁻¹ * (1 / 8)) := by
    have e3 : t ^ 4 * (t⁻¹ * (1 / 8)) = t ^ 3 / 8 := by field_simp
    rw [e3]
    have : (t ^ 3 + t ^ 4) ^ 2 = t ^ 6 * (1 + t) ^ 2 := by ring
    rw [this]
    have h6 : t ^ 6 ≤ t ^ 3 / 512 := by nlinarith [pow_nonneg h0.le 3]
    have : (1 + t) ^ 2 ≤ 2 := by nlinarith
    nlinarith [pow_nonneg h0.le 6]
  have hinvpos : 1 ≤ t⁻¹ := by
    rw [one_le_inv₀ h0]; linarith
  nlinarith [mul_pos h0 h0]

/-- `(tt k ^ 2)⁻¹ = k ^ (1/8)`. -/
private theorem tt_sq_inv {k : ℕ} (hk : 0 < k) : (tt k ^ 2)⁻¹ = (k : ℝ) ^ ((1 : ℝ) / 8) := by
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have : tt k ^ 2 = (k : ℝ) ^ (-((1 : ℝ) / 8)) := by
    unfold tt
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  rw [this, Real.rpow_neg hx.le, inv_inv]

/-- `BigX711Ineq k` holds for all large `k`. -/
private theorem eventually_x711ineq : ∀ᶠ k : ℕ in atTop, BigX711Ineq k := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_ge_rpow (c := 2) (δ := (1 : ℝ) / 8) (by norm_num), eventually_gt_atTop 0] with k ⟨h0,
        h1⟩ hr hk
  have hx : (0 : ℝ) < k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold BigX711Ineq
  rw [eps_neg_quarter_eq hk, eps_neg_half_eq hk, eps_eq_tt hk]
  set t := tt k with ht
  have t2 : t ^ 2 ≤ 1 / 256 := by nlinarith
  have t3 : t ^ 3 ≤ 1 / 4096 := by nlinarith [sq_nonneg t]
  have t4 : t ^ 4 ≤ 1 / 65536 := by nlinarith [sq_nonneg t]
  have hti : 1 ≤ t⁻¹ := by rw [one_le_inv₀ h0]; linarith
  have hsq : (t ^ 2)⁻¹ = (k:ℝ) ^ ((1 : ℝ) / 8) := tt_sq_inv hk
  have hsq1 : t⁻¹ ≤ (t ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity); nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn : (t⁻¹ - 1) ≤ (⌊t⁻¹⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one t⁻¹; linarith
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ t ^ 4 by nlinarith [pow_nonneg h0.le 4])
        (2 * ⌊t⁻¹⌋₊)
    push_cast at hb
    have e : t ^ 4 * t⁻¹ = t ^ 3 := by field_simp
    nlinarith [pow_pos h0 4, pow_pos h0 3]
  · rw [hsq]
    have hp : 0 < (k:ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hx _
    have e1 : (k:ℝ) = (k:ℝ) ^ ((7 : ℝ) / 8) * (k:ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hx]; norm_num
    have e2 : (k:ℝ) ^ ((1 : ℝ) / 8) * (k:ℝ) ^ ((3 : ℝ) / 4) = (k:ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hx]; norm_num
    have hq : 0 < (k:ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_pos_of_pos hx _
    nlinarith
  · have a1 := Real.add_one_le_exp (t ^ 4)
    have hy : 0 ≤ 2 * t⁻¹ := by positivity
    have a2 := one_add_rpow_le_exp (e := t ^ 4) (by positivity) hy
    have e : t ^ 4 * (2 * t⁻¹) = 2 * t ^ 3 := by field_simp
    rw [e] at a2
    have a3 := exp_le_two (x := t ^ 4 + 2 * t ^ 3) (by linarith)
    rw [Real.exp_add] at a3
    have a4 : 0 < Real.exp (2 * t ^ 3) := Real.exp_pos _
    have a5 : (1 + t ^ 4) * (1 + t ^ 4) ^ (2 * t⁻¹) ≤ Real.exp (t ^ 4) * Real.exp (2 * t ^ 3) :=
      mul_le_mul (by linarith) a2 (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    linarith
  · set n := ⌊2 * t⁻¹⌋₊ + ⌊2 * (t ^ 2)⁻¹⌋₊ - 1 with hn
    have hn1 : (n : ℝ) ≤ 2 * t⁻¹ + 2 * (t ^ 2)⁻¹ := by
      have : n ≤ ⌊2 * t⁻¹⌋₊ + ⌊2 * (t ^ 2)⁻¹⌋₊ := Nat.sub_le _ _
      have h' : (n : ℝ) ≤ (⌊2 * t⁻¹⌋₊ : ℝ) + (⌊2 * (t ^ 2)⁻¹⌋₊ : ℝ) := by exact_mod_cast this
      have f1 := Nat.floor_le (show 0 ≤ 2 * t⁻¹ by positivity)
      have f2 := Nat.floor_le (show 0 ≤ 2 * (t ^ 2)⁻¹ by positivity)
      linarith
    have hp : (1 + t ^ 4) ^ n ≤ Real.exp (t ^ 4) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 4)]) n
    rw [← Real.exp_nat_mul] at hp
    have hb : (n : ℝ) * t ^ 4 ≤ 1 / 2 := by
      have e1 : t⁻¹ * t ^ 4 = t ^ 3 := by field_simp
      have e2 : (t ^ 2)⁻¹ * t ^ 4 = t ^ 2 := by field_simp
      have : (n : ℝ) * t ^ 4 ≤ (2 * t⁻¹ + 2 * (t ^ 2)⁻¹) * t ^ 4 :=
        mul_le_mul_of_nonneg_right hn1 (by positivity)
      nlinarith
    exact hp.trans (exp_le_two hb)

/-- A `BookBasis` with `p0Min = 1/2` (the structure only asks `0 < p0Min < 1`). -/
@[expose] noncomputable def basisHalf : BookBasis := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The `p0Min` of `basisHalf` is `1/2`. -/
theorem basisHalf_p0Min : basisHalf.p0Min = 1 / 2 := rfl

/-- Eventually `2 * eps k ^ (1/2) < basisHalf.p0Min`. -/
private theorem eventually_hp0Min613 : ∀ᶠ k : ℕ in atTop, 2 * eps k ^ ((1 : ℝ) / 2) <
    basisHalf.p0Min := by
  filter_upwards [eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0] with k
      ⟨h0, h1⟩ hk
  rw [eps_half_eq hk, basisHalf_p0Min]; nlinarith

/-- `Book.BigX72 (2/5) l` holds for all large `l`. -/
private theorem eventually_x72 : ∀ᶠ l : ℕ in atTop, Book.BigX72 (2 / 5) l := by
  filter_upwards [eventually_ge_rpow (c := 3) (δ := (3 : ℝ) / 4) (by norm_num), eventually_ge_atTop
      2]
    with l h hl
  refine ⟨?_, ?_⟩
  · have : (3 : ℝ) ≤ (⌈(l:ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) := h.trans (Nat.le_ceil _)
    exact_mod_cast this
  · have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    norm_num; linarith

/-- The package of `k`-only facts needed for `BigX71` and `BigZZ81` holds for all large `k`. -/
private theorem eventually_kfacts : ∀ᶠ k : ℕ in atTop,
    16 ≤ k ∧ BigHeightUpperBound k ∧ okFun26 k - okFun28 k ≤ k ∧ BigZZ82 k ∧ BigX711Ineq k ∧
      BigX78 k ∧ BigX79 k ∧ 0 < 1 - 2 * eps k ^ ((1 : ℝ) / 4) := by
  filter_upwards [eventually_ge_atTop 16, eventually_hub, eventually_ok2628, eventually_zz82,
    eventually_x711ineq, eventually_x78_core, eventually_x79,
    eventually_tt_le (show (0 : ℝ) < 1 / 4 by norm_num), eventually_gt_atTop 0]
    with k a1 a2 a3 a4 a5 a6 a7 ⟨h0, h1⟩ hk
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
  rw [eps_quarter_eq hk]; linarith

/-- Beyond some threshold `N`, every `k` satisfies the full `k`-only package of
`eventually_kfacts`. -/
theorem exists_kfacts : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    16 ≤ k ∧ BigHeightUpperBound k ∧ okFun26 k - okFun28 k ≤ k ∧ BigZZ82 k ∧ BigX711Ineq k ∧
      BigX78 k ∧ BigX79 k ∧ 0 < 1 - 2 * eps k ^ ((1 : ℝ) / 4) :=
  eventually_atTop.mp eventually_kfacts

/-- `BigBlue41 (2/5) l` holds for all large `l`. -/
private theorem eventually_bigBlue41_25 : ∀ᶠ l : ℕ in atTop, BigBlue41 (2 / 5) l := by
  filter_upwards [eventually_bigBlue41 (μ0 := 2 / 5) (μ1 := 2 / 5) (by norm_num)] with l h
  exact h _ ⟨le_rfl, le_rfl⟩

/-- `BigY65Bblue l` holds for all large `l`. -/
theorem eventually_Y65_l : ∀ᶠ l : ℕ in atTop, BigY65Bblue l := by
  obtain ⟨l0, hl0⟩ := exists_BigY65Bblue
  filter_upwards [eventually_ge_atTop l0] with l hl k hk
  exact hl0 k (le_trans hl hk)

/-- The composite thresholds of `ramseyNumber_diag_le_of_sizeConditions` at `μ = 2/5`, jointly for
all large `l`. -/
private theorem eventually_main11_composite : ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
    BigBlue41 (2 / 5) l ∧ BigRed51 (2 / 5) l ∧ BigRed53 (2 / 5) l ∧ BigY65Bblue l ∧
    BigX75 (2 / 5) l ∧ BigX71 (2 / 5) l ∧ BigZZ81 (2 / 5) l := by
  obtain ⟨N0, hN0⟩ := exists_kfacts
  have h : ∀ᶠ l : ℕ in atTop, N0 ≤ l ∧ BigBlue41 (2 / 5) l ∧ BigRed51 (2 / 5) l ∧
      BigRed53 (2 / 5) l ∧ BigY65Bblue l ∧ Book.BigX72 (2 / 5) l := by
    filter_upwards [eventually_ge_atTop N0, eventually_bigBlue41_25,
      bigRed51 (μ := 2 / 5) (by norm_num), bigRed53 (μ := 2 / 5) (by norm_num) (by norm_num),
      eventually_Y65_l, eventually_x72] with l a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨a, b, c, d, e, f⟩ := hN l hl
  have x75 : BigX75 (2 / 5) l :=
    ⟨b, d, e, fun k hk => ⟨(hN0 k (a.trans hk)).2.1, (hN0 k (a.trans hk)).1,
      (hN0 k (a.trans hk)).2.2.1⟩⟩
  have x74 : BigX74 (2 / 5) l := ⟨x75, d⟩
  have x710 : BigX710 (2 / 5) l := ⟨x75, d⟩
  have x711 : BigX711 (2 / 5) l :=
    ⟨x75, d, e, fun k hk => (hN0 k (a.trans hk)).2.2.2.2.1⟩
  have x712 : BigX712 (2 / 5) l :=
    ⟨x711, x710, fun k hk => (hN0 k (a.trans hk)).2.2.2.2.2.2.1⟩
  have x76 : BigX76 (2 / 5) l :=
    ⟨b, x712, fun k hk => ⟨(hN0 k (a.trans hk)).2.2.2.2.2.1, (hN0 k (a.trans hk)).2.2.2.2.2.2.2⟩⟩
  have x71 : BigX71 (2 / 5) l := ⟨b, f, x74, x76⟩
  have zz : BigZZ81 (2 / 5) l :=
    ⟨b, c, d, e, fun k hk => ⟨(hN0 k (a.trans hk)).2.1, (hN0 k (a.trans hk)).2.2.2.1,
      (hN0 k (a.trans hk)).1⟩⟩
  exact ⟨b, c, d, e, x75, x71, zz⟩

/-- Everything in `ramseyNumber_diag_le_of_sizeConditions`'s hypothesis list EXCEPT `hok111_le` and
`hxsmall`, at
`μ = 2/5`, `l = k`, with `basis = basisHalf`, holds for all large `k`. -/
theorem eventually_main11_all_but_two : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    basisHalf.p0Min ≤ 1 / 2 ∧ 2 * eps k ^ ((1 : ℝ) / 2) < basisHalf.p0Min ∧
    BigX71 (2 / 5) k ∧ BigRed53 (2 / 5) k ∧ BigBlue41 (2 / 5) k ∧ BigY65Bblue k ∧
    16 ≤ k ∧ ((1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1) ∧
    ((1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2) ∧ (eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3) ∧
    (1 / (k : ℝ) < 1 / 2 - 3 * eps k) ∧ (1 ≤ (2 / 5 : ℝ) ^ 2 * (k : ℝ)) ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1) ∧
    BigX75 (2 / 5) k ∧ Inequality85 k ∧ BigZZ81 (2 / 5) k ∧ BigHeightUpperBound k ∧
    Big39 k ∧ Big42a k ∧ Big42b k ∧ Inequality86 (2 / 5) k ∧
    ((2 / (1 - (2 / 5 : ℝ))) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ (1 / 2 ^ 19 : ℝ)) ∧
    (3 / ((k : ℝ) * Real.log 2) ≤ (1 / 2 ^ 19 : ℝ)) := by
  obtain ⟨N1, h1⟩ := eventually_main11_explicit
  obtain ⟨N2, h2⟩ := eventually_main11_composite
  obtain ⟨N3, h3⟩ := eventually_atTop.mp eventually_hp0Min613
  obtain ⟨N4, h4⟩ := exists_kfacts
  refine ⟨max (max N1 N2) (max N3 N4), fun k hk => ?_⟩
  have hk1 : N1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : N2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk3 : N3 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk4 : N4 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨a16, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1 k hk1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2 k hk2
  exact ⟨le_of_eq basisHalf_p0Min, h3 k hk3, b6, b3, b1, b4, a16, a2, a3, a4, a5, a6, a7, b5,
    a8, b7, (h4 k hk4).2.1, a9, a10, a11, a12, a13, a14⟩

end CGMS

end Main11CompositeEventually

/-!
### The binary entropy function `binEntropyTwo`

Lean counterpart of `The_Proof.thy` lines 10–92: the binary entropy function `binEntropyTwo` (in
the base-`2`
logarithm convention, using `Real.logb 2` throughout) and its basic properties
`binEntropyTwo_zero`, `binEntropyTwo_one`,
`binEntropyTwo_one_sub`, `binEntropyTwo_nonneg`, `binEntropyTwo_half_mono`,
`binEntropyTwo_half_mono'`, `binEntropyTwo_half`, `binEntropyTwo_le_one` and
`logb_choose_le_mul_binEntropy`. This is pure
real analysis, with no `Book` context needed.
-/

section TheProofH

namespace CGMS


/-- **`binEntropyTwo`**: the binary entropy function in base-2 logarithm convention,
`-p·log₂p - (1-p)·log₂(1-p)`. Lean counterpart of Isabelle's `H`
(`The_Proof.thy` line 10). -/
@[expose] noncomputable def binEntropyTwo (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2
    (1 - p)

/-- **`binEntropyTwo`** coincides with Mathlib's own `Real.binEntropy`, scaled to
base 2. Unconditional (no positivity side conditions), since
`Real.log_inv` holds for all reals including the `log`/`logb` junk
values at `0`. -/
theorem binEntropyTwo_eq_binEntropy_div_log2 (p : ℝ) : binEntropyTwo p = Real.binEntropy p /
    Real.log 2 := by
  unfold binEntropyTwo
  rw [binEntropy_eq_mul_log_inv]
  simp only [Real.logb, Real.log_inv]
  ring

/-- `binEntropyTwo 0 = 0`. -/
private theorem binEntropyTwo_zero : binEntropyTwo 0 = 0 := by simp [binEntropyTwo, Real.logb_zero,
    Real.logb_one]

/-- `binEntropyTwo 1 = 0`. -/
private theorem binEntropyTwo_one : binEntropyTwo 1 = 0 := by simp [binEntropyTwo, Real.logb_zero,
    Real.logb_one]

/-- `binEntropyTwo` is symmetric about `1/2`: `binEntropyTwo (1 - p) = binEntropyTwo p`. -/
theorem binEntropyTwo_one_sub (p : ℝ) : binEntropyTwo (1 - p) = binEntropyTwo p := by
  unfold binEntropyTwo
  have heq : (1 : ℝ) - (1 - p) = p := by ring
  rw [heq]
  ring

/-- `binEntropyTwo p ≥ 0` for `p ∈ [0, 1]`. -/
theorem binEntropyTwo_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binEntropyTwo p := by
  rw [binEntropyTwo_eq_binEntropy_div_log2]
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg (by norm_num))

/-- Going up, from `0` to `1/2`. -/
private theorem binEntropyTwo_half_mono {p' p : ℝ} (h0 : 0 ≤ p') (hp'p : p' ≤ p) (hp : p ≤ 1 / 2) :
    binEntropyTwo p' ≤ binEntropyTwo p := by
  rw [binEntropyTwo_eq_binEntropy_div_log2, binEntropyTwo_eq_binEntropy_div_log2]
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbe : Real.binEntropy p' ≤ Real.binEntropy p := by
    rcases hp'p.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (Real.binEntropy_strictMonoOn (Set.mem_Icc.mpr ⟨h0, by linarith⟩)
        (Set.mem_Icc.mpr ⟨by linarith, by norm_num; linarith⟩) hlt).le
  exact div_le_div_of_nonneg_right hbe hlog2pos.le

/-- Going down, from `1/2` to `1`. -/
theorem binEntropyTwo_half_mono' {p' p : ℝ} (hp' : 1 / 2 ≤ p') (hp'p : p' ≤ p) (hp : p ≤ 1) :
    binEntropyTwo p ≤ binEntropyTwo p' := by
  have h1 := binEntropyTwo_half_mono (p' := 1 - p) (p := 1 - p') (by linarith) (by linarith) (by
      linarith)
  rwa [binEntropyTwo_one_sub, binEntropyTwo_one_sub] at h1

/-- `binEntropyTwo (1/2) = 1`. -/
private theorem binEntropyTwo_half : binEntropyTwo (1 / 2 : ℝ) = 1 := by
  have heq : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [heq, binEntropyTwo_eq_binEntropy_div_log2, Real.binEntropy_two_inv]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- `binEntropyTwo p ≤ 1` for `p ∈ [0, 1]`. -/
private theorem binEntropyTwo_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : binEntropyTwo p ≤ 1 := by
  rcases le_total p (1 / 2 : ℝ) with hle | hge
  · linarith [binEntropyTwo_half_mono h0 hle (le_refl (1 / 2 : ℝ)), binEntropyTwo_half]
  · linarith [binEntropyTwo_half_mono' (le_refl (1 / 2 : ℝ)) hge h1, binEntropyTwo_half]

/-- **`H_12_1`**: `log₂(a choose b) ≤ a·binEntropyTwo(b/a)`. Credited by Isabelle's
own proof to Fedor Petrov (mathoverflow). Lean counterpart of
`The_Proof.thy` lines 69–92. -/
theorem logb_choose_le_mul_binEntropy {a b : ℕ} (hab : b ≤ a) :
    Real.logb 2 (a.choose b : ℝ) ≤ (a : ℝ) * binEntropyTwo ((b : ℝ) / a) := by
  by_cases htrivial : a = b ∨ b = 0
  · rcases htrivial with heq | hb0
    · rw [heq]
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · subst hb0; simp [binEntropyTwo]
      · have hbb : (b : ℝ) / b = 1 := div_self (by exact_mod_cast hbpos.ne')
        rw [hbb]; simp [Nat.choose_self, binEntropyTwo]
    · subst hb0; simp [Nat.choose_zero_right, binEntropyTwo]
  · push Not at htrivial
    obtain ⟨hane, hb0⟩ := htrivial
    have hb_lt_a : b < a := lt_of_le_of_ne hab (Ne.symm hane)
    have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le b) hb_lt_a
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    set p : ℝ := (b : ℝ) / a with hpdef
    have hp0 : 0 < p := by rw [hpdef]; positivity
    have hp1 : p < 1 := by
      rw [hpdef, div_lt_one haR]; exact_mod_cast hb_lt_a
    have h1mppos : (0 : ℝ) < 1 - p := by linarith
    -- binomial bound: `(a choose b)·p^b·(1-p)^(a-b) ≤ 1`.
    have hbin : (a.choose b : ℝ) * p ^ b * (1 - p) ^ (a - b) ≤ 1 := by
      have hterm_eq : (a.choose b : ℝ) * p ^ b * (1 - p) ^ (a - b) =
          p ^ b * (1 - p) ^ (a - b) * (a.choose b : ℝ) := by ring
      rw [hterm_eq]
      have hmem : b ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
      have hle : p ^ b * (1 - p) ^ (a - b) * (a.choose b : ℝ) ≤
          ∑ m ∈ Finset.range (a + 1), p ^ m * (1 - p) ^ (a - m) * (a.choose m : ℝ) :=
        Finset.single_le_sum
          (f := fun m => p ^ m * (1 - p) ^ (a - m) * (a.choose m : ℝ))
          (fun i _ => by positivity) hmem
      have hsum_eq : ∑ m ∈ Finset.range (a + 1), p ^ m * (1 - p) ^ (a - m) * (a.choose m : ℝ) =
          (p + (1 - p)) ^ a := (add_pow p (1 - p) a).symm
      have hone : p + (1 - p) = (1 : ℝ) := by ring
      rw [hsum_eq, hone, one_pow] at hle
      exact hle
    -- take `log₂` of both sides.
    have hprodpos : (0 : ℝ) < (a.choose b : ℝ) * p ^ b * (1 - p) ^ (a - b) := by
      have hchoosepos : (0 : ℝ) < (a.choose b : ℝ) := by
        exact_mod_cast Nat.choose_pos hab
      positivity
    have hlogle : Real.logb 2 ((a.choose b : ℝ) * p ^ b * (1 - p) ^ (a - b)) ≤ Real.logb 2 1 :=
      Real.logb_le_logb_of_le (by norm_num) hprodpos hbin
    rw [Real.logb_one] at hlogle
    have hchoosepos : (0 : ℝ) < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hab
    have hne1 : (a.choose b : ℝ) * p ^ b ≠ 0 := mul_ne_zero hchoosepos.ne' (by positivity)
    have hne2 : (1 - p) ^ (a - b) ≠ 0 := by positivity
    have hlogeq : Real.logb 2 ((a.choose b : ℝ) * p ^ b * (1 - p) ^ (a - b)) =
        Real.logb 2 (a.choose b : ℝ) + (b : ℝ) * Real.logb 2 p +
          ((a - b : ℕ) : ℝ) * Real.logb 2 (1 - p) := by
      rw [Real.logb_mul hne1 hne2, Real.logb_mul hchoosepos.ne' (by positivity),
        Real.logb_pow, Real.logb_pow]
    rw [hlogeq] at hlogle
    have hab_cast : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub hb_lt_a.le
    rw [hab_cast] at hlogle
    unfold binEntropyTwo
    rw [hpdef]
    have hfield : (a : ℝ) * (-((b : ℝ) / a) * Real.logb 2 ((b : ℝ) / a) -
        (1 - (b : ℝ) / a) * Real.logb 2 (1 - (b : ℝ) / a)) =
        -(b : ℝ) * Real.logb 2 ((b : ℝ) / a) - ((a : ℝ) - b) * Real.logb 2 (1 - (b : ℝ) / a) := by
      field_simp
    rw [hfield, ← hpdef]
    linarith [hlogle]

end CGMS

end TheProofH

/-!
### The bounding functions `gg`, `f1`, `f2`, `ff`, `ffGG`

Lean counterpart of `The_Proof.thy` lines 94–134: the bounding function `gg` (the specialisation of
`GG` to `μ = 2/5`), the functions `f1`, `f2`, `ff` (built from `binEntropyTwo`), `ffGG`, and the
finite bounds
`f1_le`, `ff_le4` and `ff_bigG_bound`.
-/

section TheProofFF

namespace CGMS

/-- **`gg`**: `GG` specialized to `μ = 2/5`. Lean counterpart of
Isabelle's `gg` (`The_Proof.thy` line 94). -/
@[expose] noncomputable def gg (x y : ℝ) : ℝ := bigG (2 / 5) x y

/-- Closed-form expansion of `gg`. Lean counterpart of Isabelle's
`gg_eq` (`The_Proof.thy` line 96). -/
theorem gg_eq (x y : ℝ) :
    gg x y = Real.logb 2 (5 / 2) + x * Real.logb 2 (5 / 3) + y * Real.logb 2
        (2 * (x + y) / (5 * y)) := by
  unfold gg bigG
  have h1 : (1 : ℝ) / (2 / 5) = 5 / 2 := by norm_num
  have h2 : (1 : ℝ) / (1 - 2 / 5) = 5 / 3 := by norm_num
  have h3 : (2 : ℝ) / 5 * (x + y) / y = 2 * (x + y) / (5 * y) := by ring
  rw [h1, h2, h3]

/-- **`f1`**: `x + y + (2-x)·binEntropyTwo(1/(2-x))`. Lean counterpart of
Isabelle's `f1` (`The_Proof.thy` line 99). -/
@[expose] noncomputable def f1 (x y : ℝ) : ℝ := x + y + (2 - x) * binEntropyTwo (1 / (2 - x))

/-- **`f2`**: `f1 x y - (1/(40·ln2))·((1-x)/(2-x))`. Lean counterpart
of Isabelle's `f2` (`The_Proof.thy` line 101). -/
@[expose]
noncomputable def f2 (x y : ℝ) : ℝ := f1 x y - (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x))

/-- **`ff`**: `if x < 3/4 then f1 x y else f2 x y`. Lean counterpart of
Isabelle's `ff` (`The_Proof.thy` line 103). -/
@[expose] noncomputable def ff (x y : ℝ) : ℝ := if x < 3 / 4 then f1 x y else f2 x y

/-- **`ffGG`**: `max 1.9 (min (ff x y) (bigG μ x y))`. Lean counterpart
of Isabelle's `ffGG` (`The_Proof.thy` lines 106–107). -/
@[expose] noncomputable def ffGG (μ x y : ℝ) : ℝ := max 1.9 (min (ff x y) (bigG μ x y))

/-- **`f1_le`**: `f1 x y ≤ y+2`, given `x≤1`. Lean counterpart of
Isabelle's `f1_le` (`The_Proof.thy` lines 113–118). -/
private theorem f1_le {x : ℝ} (hx : x ≤ 1) (y : ℝ) : f1 x y ≤ y + 2 := by
  unfold f1
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have hinv_le1 : 1 / (2 - x) ≤ 1 := by rw [div_le_one h2mx_pos]; linarith
  have hinv_nn : (0 : ℝ) ≤ 1 / (2 - x) := by positivity
  have hHle1 := binEntropyTwo_le_one hinv_nn hinv_le1
  nlinarith [mul_le_mul_of_nonneg_left hHle1 h2mx_pos.le]

/-- **`ff_le4`**: `ff x y ≤ 4`, given `x≤1`, `y≤1`. Lean counterpart of
Isabelle's `ff_le4` (`The_Proof.thy` lines 120–129). -/
private theorem ff_le4 {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : ff x y ≤ 4 := by
  have hff_le_f1 : ff x y ≤ f1 x y := by
    unfold ff
    split_ifs with hcase
    · exact le_refl _
    · unfold f2
      have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
      have h1mx_nn : (0 : ℝ) ≤ 1 - x := by linarith
      have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hnn : (0 : ℝ) ≤ (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)) := by positivity
      linarith
  linarith [hff_le_f1, f1_le hx y, hy]

/-- **`ff_bigG_bound`**: `ffGG μ x y ≤ 4`, given `x≤1`, `y≤1`. Lean
counterpart of Isabelle's `ff_bigG_bound` (`The_Proof.thy` lines
131–134). -/
theorem ff_bigG_bound {μ x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : ffGG μ x y ≤ 4 := by
  unfold ffGG
  apply max_le (by norm_num)
  exact le_trans (min_le_left _ _) (ff_le4 hx hy)

end CGMS

end TheProofFF

/-!
### The `DD` and `le_bigG` bounds in `From_11_1_Body`

Lean counterpart of `The_Proof.thy` lines 382–414, inside the proof of `From_11_1_Body` (in a
`Book` context with `l = k`): dividing the conclusions of `From_11_3` and `From_11_2` by `k` and
recasting them in terms of `FF` and `GG`, with `x := t / k` and `y := s / k`, where
`t := card (Step_class {red_step})` and `s := card (Step_class {dboost_step})`.
-/

section TheProofFromEleven1DDLeGG

namespace CGMS

open SimpleGraph

/-- **`ok_fun_11_1`**: `max(ok_fun_11_2 μ k)(2-ok_fun_61 p0Min k)`.
Lean counterpart of Isabelle's `ok_fun_11_1` (`The_Proof.thy` line
432). -/
@[expose] noncomputable def okFun111 (basis : BookBasis) (μ : ℝ) (k : ℕ) : ℝ :=
  max (okFun112 μ k) (2 - okFun61 basis.p0Min k)

namespace Book

variable (B : Book)

/-- **`From_11_1_Body`'s `DD`**: `log₂(n+1)/k ≤ FF k (t/k) (s/k) +
(2-ok_fun_61 p0Min k)/k`. Lean counterpart of `The_Proof.thy` lines
382–387, 409–414. -/
theorem from_11_1_DD (hlk : B.l = B.k)
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B : BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3) (hp0Min : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min)
    (hY0card : B.n / 2 ≤ B.Y0.card) (hp0half : 1 / 2 ≤ B.p0) :
    Real.logb 2 ((B.n : ℝ) + 1) / B.k ≤
      bigF B.k (((B.redSteps B.haltedPoint).card : ℝ) / B.k)
        ((B.stepClass_dboostStep_finite.toFinset.card : ℝ) / B.k) +
        (2 - okFun61 B.basis.p0Min B.k) / B.k := by
  have h113 := B.logb_card_succ_le_logb_ramseyNumber hlk big53 bigblue bigY65B hk16 big1 big2 big13
      hp0Min hY0card hp0half
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have hkpos : 0 < B.k := B.k_pos
  have hkR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have htk : t < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    omega
  have hdiv : Real.logb 2 ((B.n : ℝ) + 1) / B.k ≤
      (Real.logb 2 (ramseyNumber ![B.k, (B.k - t)] : ℝ) + (S.card : ℝ) + (t : ℝ) + 2 -
        okFun61 B.basis.p0Min B.k) / B.k :=
    div_le_div_of_nonneg_right h113 hkR.le
  have hfloor : ⌊(B.k : ℝ) - (t : ℝ) / B.k * B.k⌋₊ = B.k - t := by
    have heq2 : (B.k : ℝ) - (t : ℝ) / B.k * B.k = ((B.k - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub htk.le]
      field_simp
    rw [heq2]
    exact Nat.floor_natCast _
  have heq : (Real.logb 2 (ramseyNumber ![B.k, (B.k - t)] : ℝ) + (S.card : ℝ) + (t : ℝ) + 2 -
      okFun61 B.basis.p0Min B.k) / B.k =
      bigF B.k ((t : ℝ) / B.k) ((S.card : ℝ) / B.k) + (2 - okFun61 B.basis.p0Min B.k) / B.k := by
    unfold bigF
    rw [hfloor]
    field_simp
    ring
  rw [heq] at hdiv
  exact hdiv

/-- **`From_11_1_Body`'s `le_bigG`**: `log₂(n+1)/k ≤ GG μ (t/k) (s/k) +
ok_fun_11_1 μ k/k`. Lean counterpart of `The_Proof.thy` lines 389–407.
-/
theorem from_11_1_le_bigG (hlk : B.l = B.k)
    (bigX71 : BigX71 B.μ B.k) (big53 : BigRed53 B.μ B.l) (big41 : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hX0card : B.n / 2 ≤ B.X0.card) (hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hbigμ : 1 ≤ B.μ ^ 2 * (B.k : ℝ))
    (hbig_le1 : (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40) < 1)
    (bigX75 : BigX75 B.μ B.l) (ineq85 : Inequality85 B.k) (bigzz81 : BigZZ81 B.μ B.l)
    (hub : BigHeightUpperBound B.k) (big39 : Big39 B.k) (big42a : Big42a B.k) (big42b : Big42b B.k)
    (ineq86 : Inequality86 B.μ B.k) :
    Real.logb 2 ((B.n : ℝ) + 1) / B.k ≤
      bigG B.μ (((B.redSteps B.haltedPoint).card : ℝ) / B.k)
        ((B.stepClass_dboostStep_finite.toFinset.card : ℝ) / B.k) +
        okFun111 B.basis B.μ B.k / B.k := by
  have h112 := B.logb_card_succ_le hlk bigX71 big53 big41 bigY65B hk16 big1 big2 hX0card hεbound
      hbigμ
    hbig_le1 bigX75 ineq85 bigzz81 hub big39 big42a big42b ineq86
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have hkpos : 0 < B.k := B.k_pos
  have hkR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have hdiv : Real.logb 2 ((B.n : ℝ) + 1) / B.k ≤
      ((B.k : ℝ) * Real.logb 2 (1 / B.μ) + (t : ℝ) * Real.logb 2 (1 / (1 - B.μ)) +
        (S.card : ℝ) * Real.logb 2 (ratio112 B.μ S.card t) + okFun112 B.μ B.k) / B.k :=
    div_le_div_of_nonneg_right h112 hkR.le
  -- `ratio112 μ S.card t = μ·(x+y)/y` where `x:=t/k`, `y:=S.card/k` (`GG`'s own `y`-term
  -- argument), an identity holding even at `S.card=0` since both sides are then multiplied
  -- by `y=0`.
  have heq : ((B.k : ℝ) * Real.logb 2 (1 / B.μ) + (t : ℝ) * Real.logb 2 (1 / (1 - B.μ)) +
      (S.card : ℝ) * Real.logb 2 (ratio112 B.μ S.card t) + okFun112 B.μ B.k) / B.k =
      bigG B.μ ((t : ℝ) / B.k) ((S.card : ℝ) / B.k) + okFun112 B.μ B.k / B.k := by
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · rw [hS0]
      unfold bigG
      simp
      field_simp
    · have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
      have hratioeq : ratio112 B.μ S.card t =
          B.μ * ((t : ℝ) / B.k + (S.card : ℝ) / B.k) / ((S.card : ℝ) / B.k) := by
        unfold ratio112
        field_simp
        ring
      rw [hratioeq]
      unfold bigG
      field_simp
  rw [heq] at hdiv
  have hokle : okFun112 B.μ B.k / B.k ≤ okFun111 B.basis B.μ B.k / B.k := by
    apply div_le_div_of_nonneg_right _ hkR.le
    unfold okFun111
    exact le_max_left _ _
  linarith [hdiv, hokle]

end Book

end CGMS

end TheProofFromEleven1DDLeGG
