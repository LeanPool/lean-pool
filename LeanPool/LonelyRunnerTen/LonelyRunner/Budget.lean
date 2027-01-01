/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.Push
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# T7  Budget conditions as exact rational statements

With `g = 1/(n+1)`, `δ = 1/(n+1-j-σ)`, `σ = a/8`, `R_δ = δ - g`:

* `WithinBudget g R k ρ m` : the real inequality `2 g k + 2 R √(2 k m) ≤ ρ` (`m = min ρ j`).
* `withinQ g R k ρ m`      : `2 g k ≤ ρ ∧ 8 R² k m ≤ (ρ - 2 g k)²`, over `ℚ`, decidable.
* `withinQ_iff`            : the two agree when `R ≥ 0`.
* `AllOK ρmin n j s a`     : the whole test for `(n, j, s)` at `σ = a/8`:
    `δ < 1/2` (i.e. `2 < n+1-j-σ`), every pair `(k, ρ)` with `ρmin ≤ ρ ≤ j-s+1`,
    `1 ≤ k ≤ n-j-2+ρ`, the whole set `(n-s, j-s+1)`, and, when `s ≥ 1`, `2 R² ≤ (1/2 - g)²`.
  `ρmin = 1` is the test exactly as specified; `ρmin = 2` sets rank-1 proper flats aside.
* `AllOK_iff`              : `AllOK` holds iff the real statements (with square roots) hold.

The test never uses floating point: everything is `ℚ` arithmetic and `Decidable` instances.
(`δ > g` holds automatically: `n+1-j-σ ≤ n+1`; this is `Rq_nonneg`.)
-/

@[expose] public section

namespace LonelyRunner.Budget

/-- `a + 2 R √c ≤ ρ  ↔  a ≤ ρ ∧ 4 R² c ≤ (ρ - a)²` for `R, c ≥ 0`. -/
theorem sqrt_budget_iff (a R c ρ : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) :
    a + 2 * R * Real.sqrt c ≤ ρ ↔ (a ≤ ρ ∧ 4 * R ^ 2 * c ≤ (ρ - a) ^ 2) := by
  have hs : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hX : 0 ≤ 2 * R * Real.sqrt c := mul_nonneg (mul_nonneg (by norm_num) hR) hs
  have e : (2 * R * Real.sqrt c) ^ 2 = 4 * R ^ 2 * c := by
    calc (2 * R * Real.sqrt c) ^ 2 = 4 * R ^ 2 * (Real.sqrt c ^ 2) := by ring
      _ = 4 * R ^ 2 * c := by rw [hsq]
  constructor
  · intro h
    have h3 : 0 ≤ (ρ - a - 2 * R * Real.sqrt c) * (ρ - a + 2 * R * Real.sqrt c) :=
      mul_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, ?_⟩
    nlinarith [h3, e]
  · rintro ⟨h1, h2⟩
    by_contra hlt
    push Not at hlt
    have h3 : 0 < (2 * R * Real.sqrt c - (ρ - a)) * (2 * R * Real.sqrt c + (ρ - a)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h3, e]

/-- `√2 · R ≤ b  ↔  2 R² ≤ b²` for `R, b ≥ 0`. -/
theorem sqrt2_iff (R b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b) :
    Real.sqrt 2 * R ≤ b ↔ 2 * R ^ 2 ≤ b ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
    calc (Real.sqrt 2 * R) ^ 2 = Real.sqrt 2 ^ 2 * R ^ 2 := by ring
      _ = 2 * R ^ 2 := by rw [h2]
  have hx : 0 ≤ Real.sqrt 2 * R := mul_nonneg hs hR
  constructor
  · intro h
    have h3 : 0 ≤ (b - Real.sqrt 2 * R) * (b + Real.sqrt 2 * R) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h3, e]
  · intro h
    by_contra hlt
    push Not at hlt
    have h3 : 0 < (Real.sqrt 2 * R - b) * (Real.sqrt 2 * R + b) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h3, e]

/-- "Within budget at level `j`" for a flat of size `k` and rank `ρ`, with `m = min ρ j`. -/
def WithinBudget (g R : ℝ) (k ρ m : ℕ) : Prop :=
  2 * g * (k : ℝ) + 2 * R * Real.sqrt (2 * (k : ℝ) * (m : ℝ)) ≤ (ρ : ℝ)

/-- The same condition after isolating the square root and squaring; exact rationals. -/
def withinQ (g R : ℚ) (k ρ m : ℕ) : Prop :=
  2 * g * (k : ℚ) ≤ (ρ : ℚ) ∧ 8 * R ^ 2 * (k : ℚ) * (m : ℚ) ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2

instance (g R : ℚ) (k ρ m : ℕ) : Decidable (withinQ g R k ρ m) := by
  unfold withinQ; infer_instance

/-- Correctness of the rational test for one flat. -/
theorem withinQ_iff (g R : ℚ) (hR : 0 ≤ R) (k ρ m : ℕ) :
    withinQ g R k ρ m ↔ WithinBudget (g : ℝ) (R : ℝ) k ρ m := by
  unfold withinQ WithinBudget
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hc : (0 : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by positivity
  rw [sqrt_budget_iff _ _ _ _ hR' hc]
  have e1 : (2 * g * (k : ℚ) ≤ (ρ : ℚ)) ↔ (2 * (g : ℝ) * (k : ℝ) ≤ (ρ : ℝ)) := by
    constructor <;> intro h <;> exact_mod_cast h
  have e3 : 4 * (R : ℝ) ^ 2 * (2 * (k : ℝ) * (m : ℝ)) = 8 * (R : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) := by
    ring
  have e2 : (8 * R ^ 2 * (k : ℚ) * (m : ℚ) ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2) ↔
      (4 * (R : ℝ) ^ 2 * (2 * (k : ℝ) * (m : ℝ)) ≤ ((ρ : ℝ) - 2 * (g : ℝ) * (k : ℝ)) ^ 2) := by
    rw [e3]
    constructor <;> intro h <;> exact_mod_cast h
  rw [e1, e2]

/-- `g = 1/(n+1)`. -/
def gq (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

/-- The denominator of `δ`: `n + 1 - j - σ` with `σ = a/8`. -/
def den (n j a : ℕ) : ℚ := (n : ℚ) + 1 - (j : ℚ) - (a : ℚ) / 8

/-- `δ = 1/(n+1-j-σ)`. -/
def deltaq (n j a : ℕ) : ℚ := 1 / den n j a

/-- `R_δ = δ - g`. -/
def Rq (n j a : ℕ) : ℚ := deltaq n j a - gq n

/-- The budget test for `(n, j, s)` at `σ = a/8`, for flats of rank `≥ ρmin`. -/
def AllOK (ρmin n j s a : ℕ) : Prop :=
  2 < den n j a ∧
  (∀ ρ ∈ Finset.Icc ρmin (j - s + 1), ∀ k ∈ Finset.Icc 1 (n - j - 2 + ρ),
      withinQ (gq n) (Rq n j a) k ρ (min ρ j)) ∧
  withinQ (gq n) (Rq n j a) (n - s) (j - s + 1) (min (j - s + 1) j) ∧
  (1 ≤ s → 2 * Rq n j a ^ 2 ≤ (1 / 2 - gq n) ^ 2)

instance (ρmin n j s a : ℕ) : Decidable (AllOK ρmin n j s a) := by
  unfold AllOK; infer_instance

/-- `R_δ ≥ 0` (i.e. `δ ≥ g`) as soon as `δ` is defined and `< 1/2`. -/
theorem Rq_nonneg {n j a : ℕ} (h : 2 < den n j a) : 0 ≤ Rq n j a := by
  unfold Rq deltaq gq
  have hpos : (0 : ℚ) < den n j a := by linarith
  have hle : den n j a ≤ (n : ℚ) + 1 := by
    unfold den
    have h1 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have h2 : (0 : ℚ) ≤ (a : ℚ) / 8 := by positivity
    linarith
  have h3 := one_div_le_one_div_of_le hpos hle
  linarith

theorem half_sub_gq_nonneg {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) ≤ 1 / 2 - ((gq n : ℚ) : ℝ) := by
  have h : gq n ≤ 1 / 2 := by
    unfold gq
    apply one_div_le_one_div_of_le (by norm_num)
    have h1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h' : ((gq n : ℚ) : ℝ) ≤ 1 / 2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h
  linarith

/-- **Correctness of the decision procedure (T7).**  `AllOK` holds exactly when `δ < 1/2` and all
the real inequalities (with square roots) of the budget test hold. -/
theorem AllOK_iff (ρmin n j s a : ℕ) (hn : 1 ≤ n) :
    AllOK ρmin n j s a ↔
      (2 < den n j a ∧
       (∀ ρ k : ℕ, ρmin ≤ ρ → ρ ≤ j - s + 1 → 1 ≤ k → k ≤ n - j - 2 + ρ →
          WithinBudget ((gq n : ℚ) : ℝ) ((Rq n j a : ℚ) : ℝ) k ρ (min ρ j)) ∧
       WithinBudget ((gq n : ℚ) : ℝ) ((Rq n j a : ℚ) : ℝ) (n - s) (j - s + 1)
          (min (j - s + 1) j) ∧
       (1 ≤ s → Real.sqrt 2 * ((Rq n j a : ℚ) : ℝ) ≤ 1 / 2 - ((gq n : ℚ) : ℝ))) := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hR := Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨h0, ?_, (withinQ_iff _ _ hR _ _ _).mp h2, ?_⟩
    · intro ρ k hρ1 hρ2 hk1 hk2
      exact (withinQ_iff _ _ hR _ _ _).mp
        (h1 ρ (Finset.mem_Icc.mpr ⟨hρ1, hρ2⟩) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
    · intro hs
      rw [sqrt2_iff _ _ hR' (half_sub_gq_nonneg hn)]
      have h4 := h3 hs
      simpa using (Rat.cast_le (K := ℝ)).mpr h4
  · rintro ⟨h0, h1, h2, h3⟩
    have hR := Rq_nonneg h0
    have hR' : (0 : ℝ) ≤ ((Rq n j a : ℚ) : ℝ) := by exact_mod_cast hR
    refine ⟨h0, ?_, (withinQ_iff _ _ hR _ _ _).mpr h2, ?_⟩
    · intro ρ hρ k hk
      rw [Finset.mem_Icc] at hρ hk
      exact (withinQ_iff _ _ hR _ _ _).mpr (h1 ρ k hρ.1 hρ.2 hk.1 hk.2)
    · intro hs
      have h4 := (sqrt2_iff _ _ hR' (half_sub_gq_nonneg hn)).mp (h3 hs)
      exact (Rat.cast_le (K := ℝ)).mp (by simpa using h4)

end LonelyRunner.Budget
