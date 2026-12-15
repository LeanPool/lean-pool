/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Lemma

/-!
# Basic properties of `Φ` (milestone A1)

The series defining `Φ` converges absolutely, and `Φ > 0` on `[0, ∞)`.
-/

@[expose] public section

open Real

noncomputable section

namespace DBN

/-- The `n`-th term of the series for `Φ` (indexed by `n + 1` instead of `n`). -/
def φterm (u : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
    * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

lemma Φ_eq_tsum (u : ℝ) : Φ u = ∑' n, φterm u n := rfl

/-- For `u ≥ 0` each term is positive: `2π(n+1)²e^{4u} ≥ 2π > 3`. -/
lemma φterm_pos {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 < φterm u n := by
  unfold φterm
  refine mul_pos ?_ (Real.exp_pos _)
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have he : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hX : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u) := one_le_mul_of_one_le_of_one_le hn he
  have key : 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)
      = Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)
        * (2 * Real.pi * (((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) - 3) := by
    have h9 : Real.exp (9 * u) = Real.exp (5 * u) * Real.exp (4 * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [h9]; ring
  rw [key]
  refine mul_pos (by positivity) ?_
  nlinarith [Real.pi_gt_three]

/-- The series for `Φ` converges absolutely for every real `u`. -/
lemma summable_φterm (u : ℝ) : Summable (φterm u) := by
  set c := Real.pi * Real.exp (4 * u) with hc
  have hcpos : 0 < c := by positivity
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1))) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 hcpos)
    simpa [Nat.cast_add, Nat.cast_one] using h
  set K := 2 * Real.pi ^ 2 * Real.exp (9 * u) + 3 * Real.pi * Real.exp (5 * u) with hK
  refine Summable.of_norm_bounded (hs.mul_left K) (fun n ↦ ?_)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have h12 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hE : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
      ≤ Real.exp (-c * ((n : ℝ) + 1)) := by
    apply Real.exp_le_exp.mpr
    have hpe : 0 < Real.pi * Real.exp (4 * u) := by positivity
    rw [hc]
    nlinarith
  have hA : 0 ≤ 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) := by positivity
  have hB : 0 ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) := by positivity
  have hB' : 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)
      ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 4 * Real.exp (5 * u) := by
    gcongr
  rw [Real.norm_eq_abs, φterm, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
          - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)|
        * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))
      ≤ (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
          + 3 * Real.pi * ((n : ℝ) + 1) ^ 4 * Real.exp (5 * u))
        * Real.exp (-c * ((n : ℝ) + 1)) := by
        gcongr
        calc _ ≤ |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)|
                + |3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)| := abs_sub _ _
          _ = 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
                + 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u) := by
              rw [abs_of_nonneg hA, abs_of_nonneg hB]
          _ ≤ _ := by linarith
    _ = K * (((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1))) := by
        rw [hK]; ring

/-- **A1.** `Φ > 0` on `[0, ∞)`. -/
theorem Φ_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Φ u :=
  (summable_φterm u).tsum_pos (fun n ↦ (φterm_pos hu n).le) 0 (φterm_pos hu 0)

/-- The series that defines `Φ` is summable for every real
`u`. So `Φ u` is its sum, not the value `0` that `∑'` takes on a family that is not summable. -/
theorem summable_Φ_series (u : ℝ) :
    Summable fun n : ℕ ↦ (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
    * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) :=
  summable_φterm u

end DBN
