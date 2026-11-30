/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Perron estimate for the compiler budgets

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 412–434.
This is the arithmetic implication of DAG node `A03_PerronEstimate`: the two budget
inequalities and their initial values imply the source's strict length bound with constant
`507 / 100`. The geometric compiler and the polynomial host are not needed for this implication.

The statement uses ordinary real sequences and natural powers. Natural-number budgets can be
cast to these sequences. All constants are explicit, without introducing new definitions.
-/

@[expose] public section

namespace Hilbert16

/-- The source's Perron functional bounds the sum of the two compiler budgets.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 412–434;
DAG node `A03_PerronEstimate`. The proof below expands the source's scalar recurrence and
justifies its final decimal constant by exact rational inequalities.

Proof: Put `s = Real.sqrt 10593`, `η = (s - 99) / 4`, `λ = 101 + s`, and
`C = 796 + 8 * η`. By `Real.sqrt_nonneg` and `Real.sq_sqrt`, we have `0 ≤ s` and
`s ^ 2 = 10593`. The exact integer inequalities
`102922 ^ 2 = 10592938084 < 10593000000 = 10593 * 1000000` and
`10593000000 < 10593143929 = 102923 ^ 2` give
`102922 / 1000 < s < 102923 / 1000`, by comparison of nonnegative squares.
In particular `2573 / 25 < s < 103`, so `49 / 50 < η < 1`,
`5098 / 25 < λ`, `5073 / 25 < λ - 1`, and `0 < C < 804`.
All divisions used below therefore have positive denominators.

Substitution gives `200 + 4 * η = λ`. Expanding with `s ^ 2 = 10593` gives
`λ * η = (s ^ 2 + 2 * s - 9999) / 4 = (297 + s) / 2 = 198 + 2 * η`.
For `Z r = n r + η * b r`, multiply the second budget inequality by `η > 0`
and add the first. These identities yield `Z (r + 1) ≤ λ * Z r + C`.
The two initial conditions give `Z 0 = 1`.

Induction gives `Z j ≤ λ ^ j + C * ∑ k ∈ Finset.range j, λ ^ k`.
At zero the sum is empty. For the successor step, multiply the induction bound by
`λ > 0` and use the scalar recurrence; distributing and shifting the summation index
gives `λ * (∑ k ∈ Finset.range j, λ ^ k) + 1 =
∑ k ∈ Finset.range (j + 1), λ ^ k`. Since `λ > 1`, `geom_sum_eq` then gives
`Z j ≤ λ ^ j + C * (λ ^ j - 1) / (λ - 1)`.
This last expression is `(1 + C / (λ - 1)) * λ ^ j - C / (λ - 1)`.
Dropping its strictly positive subtracted term proves
`Z j < (1 + C / (λ - 1)) * λ ^ j`.

Since `n j ≥ 0` and `η < 1`, we have `η * (n j + b j) ≤ Z j`.
Dividing by `η > 0` gives `n j + b j < C_len * λ ^ j`, where
`C_len = (1 + C / (λ - 1)) / η`. The rational bounds above give
`C_len < (1 + 804 / (5073 / 25)) / (49 / 50) = 1258650 / 248577`.
Finally `125865000 < 126028539 = 507 * 248577` proves
`1258650 / 248577 < 507 / 100`. Multiply by `λ ^ j > 0` to conclude.

Edge cases: the same argument works at `j = 0`, but the stated range retains the source's
`j ≥ 1`. Equality recurrences give `(n 1, b 1) = (996, 12)`, whose sum `1008` is
strictly below `(507 / 100) * λ`. No monotonicity or strict positivity of either sequence
is assumed. For natural budgets all hypotheses transport through the cast to `ℝ`;
any terminal length at most `n j + b j` inherits the bound by transitivity.

The source's displayed enclosure for `s` does not alone imply its printed narrower enclosure
for `η`. The weaker rational bounds explicitly established here suffice for the same `5.07`
constant, with no change to the recurrence or growth rate.
-/
theorem perron_estimate (n b : ℕ → ℝ)
    (hn_nonneg : ∀ r : ℕ, 0 ≤ n r) (_hb_nonneg : ∀ r : ℕ, 0 ≤ b r)
    (hn_zero : n 0 = 1) (hb_zero : b 0 = 0)
    (hn_step : ∀ r : ℕ, n (r + 1) ≤ 200 * n r + 198 * b r + 796)
    (hb_step : ∀ r : ℕ, b (r + 1) ≤ 4 * n r + 2 * b r + 8)
    (j : ℕ) (_hj : 1 ≤ j) :
    n j + b j < (507 / 100 : ℝ) * (101 + Real.sqrt 10593) ^ j := by
  let s : ℝ := Real.sqrt 10593
  let η : ℝ := (s - 99) / 4
  let lam : ℝ := 101 + s
  let C : ℝ := 796 + 8 * η
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 10593 := Real.sq_sqrt (by norm_num)
  have hs_lower : 102922 / 1000 < s := by nlinarith only [hs_nonneg, hs_sq]
  have hs_upper : s < 102923 / 1000 := by nlinarith only [hs_nonneg, hs_sq]
  have hη_lower : 49 / 50 < η := by dsimp [η]; linarith only [hs_lower]
  have hη_upper : η < 1 := by dsimp [η]; linarith only [hs_upper]
  have hη_pos : 0 < η := by linarith only [hη_lower]
  have hlam_lower : 5098 / 25 < lam := by dsimp [lam]; linarith only [hs_lower]
  have hlam_pos : 0 < lam := by linarith only [hlam_lower]
  have hden_lower : 5073 / 25 < lam - 1 := by linarith only [hlam_lower]
  have hden_pos : 0 < lam - 1 := by linarith only [hden_lower]
  have hlam_ne : lam ≠ 1 := by linarith only [hden_pos]
  have hC_pos : 0 < C := by dsimp [C]; linarith only [hη_pos]
  have hC_upper : C < 804 := by dsimp [C]; linarith only [hη_upper]
  have heig_n : 200 + 4 * η = lam := by dsimp [η, lam]; ring
  have heig_b : 198 + 2 * η = lam * η := by
    dsimp [η, lam]
    nlinarith only [hs_sq]
  let Z : ℕ → ℝ := fun r ↦ n r + η * b r
  have hZ_zero : Z 0 = 1 := by simp [Z, hn_zero, hb_zero]
  have hZ_step (r : ℕ) : Z (r + 1) ≤ lam * Z r + C := by
    calc
      Z (r + 1) ≤ (200 * n r + 198 * b r + 796) +
          η * (4 * n r + 2 * b r + 8) :=
        add_le_add (hn_step r) (mul_le_mul_of_nonneg_left (hb_step r) hη_pos.le)
      _ = (200 + 4 * η) * n r + (198 + 2 * η) * b r + C := by dsimp [C]; ring
      _ = lam * Z r + C := by rw [heig_n, heig_b]; dsimp [Z]; ring
  have hZ_sum (k : ℕ) : Z k ≤ lam ^ k + C * ∑ i ∈ Finset.range k, lam ^ i := by
    induction k with
    | zero => simp [hZ_zero]
    | succ k ih =>
        calc
          Z (k + 1) ≤ lam * Z k + C := hZ_step k
          _ ≤ lam * (lam ^ k + C * ∑ i ∈ Finset.range k, lam ^ i) + C :=
            add_le_add (mul_le_mul_of_nonneg_left ih hlam_pos.le) le_rfl
          _ = lam ^ (k + 1) + C * ∑ i ∈ Finset.range (k + 1), lam ^ i := by
            rw [geom_sum_succ, pow_succ]
            ring
  have hZ_bound : Z j ≤ lam ^ j + C * ((lam ^ j - 1) / (lam - 1)) := by
    simpa only [geom_sum_eq hlam_ne] using hZ_sum j
  have hZ_strict : Z j < (1 + C / (lam - 1)) * lam ^ j := by
    have hid : lam ^ j + C * ((lam ^ j - 1) / (lam - 1)) =
        (1 + C / (lam - 1)) * lam ^ j - C / (lam - 1) := by ring
    rw [hid] at hZ_bound
    linarith only [hZ_bound, div_pos hC_pos hden_pos]
  have hsum : n j + b j ≤ Z j / η := by
    apply (le_div_iff₀ hη_pos).2
    dsimp [Z]
    nlinarith only [hn_nonneg j, hη_upper]
  have hratio : C / (lam - 1) < 804 / (5073 / 25 : ℝ) := by
    apply (div_lt_iff₀ hden_pos).2
    linarith only [hC_upper, hden_lower]
  have hcoeff : (1 + C / (lam - 1)) / η < (507 / 100 : ℝ) := by
    apply (div_lt_iff₀ hη_pos).2
    linarith only [hratio, hη_lower]
  calc
    n j + b j ≤ Z j / η := hsum
    _ < ((1 + C / (lam - 1)) * lam ^ j) / η :=
      (div_lt_div_iff_of_pos_right hη_pos).2 hZ_strict
    _ = ((1 + C / (lam - 1)) / η) * lam ^ j := by ring
    _ < (507 / 100 : ℝ) * lam ^ j := mul_lt_mul_of_pos_right hcoeff (pow_pos hlam_pos j)

end Hilbert16
